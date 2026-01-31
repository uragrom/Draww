# -*- coding: utf-8 -*-
"""
Draww — наложение изображения на экран с режимом «клик сквозь» и настройками из трея.
"""

import sys
import os
import random

# Путь к плагину платформы Qt (исправляет ошибку в venv/некоторых установках)
try:
    import PyQt5
    _qt_root = os.path.dirname(PyQt5.__file__)
    for _cand in (os.path.join(_qt_root, "Qt5", "plugins", "platforms"),
                  os.path.join(_qt_root, "Qt", "plugins", "platforms"),
                  os.path.join(_qt_root, "plugins", "platforms")):
        if os.path.isdir(_cand):
            os.environ["QT_QPA_PLATFORM_PLUGIN_PATH"] = _cand
            break
except Exception:
    pass

from PyQt5.QtWidgets import (
    QApplication, QMainWindow, QWidget, QLabel, QSystemTrayIcon, QMenu,
    QFileDialog, QDialog, QVBoxLayout, QHBoxLayout, QFormLayout, QSlider,
    QSpinBox, QPushButton, QCheckBox, QGroupBox, QSizePolicy, QMessageBox,
    QDialogButtonBox, QScrollArea, QFrame, QGraphicsOpacityEffect, QGridLayout,
)
from PyQt5.QtCore import Qt, QPoint, QSize, QByteArray, QDataStream, QIODevice, QEvent, QTimer
from PyQt5.QtGui import QPixmap, QPainter, QColor, QIcon, QFont, QPen, QImage

import numpy as np
try:
    import cv2
    HAS_CV2 = True
except ImportError:
    HAS_CV2 = False

try:
    from PIL import Image as PILImage
    import io as _io
    HAS_PIL = True
except ImportError:
    HAS_PIL = False

# Windows API для click-through и горячих клавиш
try:
    import win32gui
    import win32con
    import win32api
    HAS_WIN32 = True
except ImportError:
    HAS_WIN32 = False


# Идентификаторы глобальных хоткеев
HOTKEY_TOGGLE_VISIBLE = 1
HOTKEY_TOGGLE_PIN = 2
HOTKEY_SETTINGS = 3
WM_HOTKEY = 0x0312


def set_click_through(hwnd, enabled):
    """Включить/выключить проход кликов сквозь окно (только Windows)."""
    if not HAS_WIN32:
        return
    try:
        style = win32gui.GetWindowLong(hwnd, win32con.GWL_EXSTYLE)
        if enabled:
            style |= win32con.WS_EX_LAYERED | win32con.WS_EX_TRANSPARENT
        else:
            style &= ~win32con.WS_EX_TRANSPARENT
        win32gui.SetWindowLong(hwnd, win32con.GWL_EXSTYLE, style)
    except Exception:
        pass


# Прозрачность только через Qt setWindowOpacity — SetLayeredWindowAttributes
# на больших окнах вызывает UpdateLayeredWindowIndirect failed.

# Лимит размера оверлея (драйвер/Windows падает на очень больших layered-окнах)
OVERLAY_MAX_SIZE = 4096


class OverlayWindow(QMainWindow):
    """Окно-оверлей с изображением; может быть «закреплено» (клики проходят сквозь)."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self._pixmap = None
        self._pinned = True
        self._opacity = 1.0
        self._keep_aspect_ratio = False  # Свободное изменение размера по умолчанию
        self.setWindowTitle("Draww — Оверлей")
        self.setAttribute(Qt.WA_TranslucentBackground)
        self.setAttribute(Qt.WA_ShowWithoutActivating)
        self.setWindowFlags(
            Qt.FramelessWindowHint
            | Qt.WindowStaysOnTopHint
            | Qt.Tool
        )
        self.setMouseTracking(True)

        central = QWidget(self)
        central.setAttribute(Qt.WA_TranslucentBackground)
        central.setStyleSheet("background: transparent;")
        self.setCentralWidget(central)
        layout = QVBoxLayout(central)
        layout.setContentsMargins(0, 0, 0, 0)
        self._label = QLabel(central)
        self._label.setStyleSheet("background: transparent;")
        self._label.setAlignment(Qt.AlignCenter)
        self._label.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Ignored)
        self._label.setScaledContents(True)
        layout.addWidget(self._label)
        
        # ВАЖНО: Разрешить уменьшение окна до любого размера
        self.setMinimumSize(1, 1)

        self._drag_pos = None
        self._resize_mode = None  # 'move' | 'n' | 's' | 'e' | 'w' | 'ne' | 'nw' | 'se' | 'sw'
        self._resize_start_global = None
        self._resize_start_geom = None
        self._label.setMouseTracking(True)
        self._label.installEventFilter(self)
        self._handle_size = 8  # Размер квадратиков-маркеров
        self._min_size = 1  # Без ограничений
        
        # Рамка для откреплённого режима
        self._border_widget = QWidget(self)
        self._border_widget.setStyleSheet("""
            background: transparent;
            border: 2px solid rgba(0, 120, 215, 1.0);
            border-radius: 0px;
        """)
        self._border_widget.setAttribute(Qt.WA_TransparentForMouseEvents)
        self._border_widget.hide()
        
        # 8 маркеров изменения размера как в Photoshop
        self._handles = {}
        handle_style = """
            background: white;
            border: 1px solid rgba(0, 120, 215, 1.0);
            border-radius: 0px;
        """
        for pos in ['nw', 'n', 'ne', 'e', 'se', 's', 'sw', 'w']:
            handle = QLabel(self)
            handle.setStyleSheet(handle_style)
            handle.setAttribute(Qt.WA_TransparentForMouseEvents)
            handle.hide()
            self._handles[pos] = handle
        
        # Убираем старые индикаторы
        self._resize_indicator = QLabel("", self)
        self._resize_indicator.setStyleSheet("""
            background: rgba(90, 159, 212, 0.7);
            color: white;
            border: none;
            border-radius: 4px;
            font-size: 16px;
            font-weight: bold;
            padding: 2px;
        """)
        self._resize_indicator.setAttribute(Qt.WA_TransparentForMouseEvents)
        self._resize_indicator.hide()
        
        
        self._update_border()

    def _hit_resize(self, pos):
        """Определить зону изменения размера (8 направлений + центр для перемещения)."""
        if self._pinned:
            return None
        w, h = self.width(), self.height()
        if w < 1 or h < 1:
            return None
        
        x, y = pos.x(), pos.y()
        margin = 15  # Увеличенная зона захвата для удобства
        
        # Проверяем углы (приоритет выше, чем стороны)
        if x <= margin and y <= margin:
            return 'nw'  # Северо-запад (верхний левый)
        if x >= w - margin and y <= margin:
            return 'ne'  # Северо-восток (верхний правый)
        if x >= w - margin and y >= h - margin:
            return 'se'  # Юго-восток (нижний правый)
        if x <= margin and y >= h - margin:
            return 'sw'  # Юго-запад (нижний левый)
        
        # Проверяем стороны
        if y <= margin:
            return 'n'  # Север (верх)
        if y >= h - margin:
            return 's'  # Юг (низ)
        if x <= margin:
            return 'w'  # Запад (лево)
        if x >= w - margin:
            return 'e'  # Восток (право)
        
        # Центр — перемещение
        return 'move'

    def eventFilter(self, obj, event):
        if obj != self._label:
            return super().eventFilter(obj, event)
        if not self._pinned and event.type() == QEvent.MouseButtonPress and event.button() == Qt.LeftButton:
            # Конвертируем позицию из координат _label в координаты окна
            window_pos = self._label.mapToParent(event.pos())
            zone = self._hit_resize(window_pos)
            if zone:
                self._resize_mode = zone
                self._resize_start_global = event.globalPos()
                self._resize_start_geom = (self.x(), self.y(), self.width(), self.height())
                if zone == 'move':
                    self._drag_pos = event.globalPos() - self.frameGeometry().topLeft()
                event.accept()
                return True
        if event.type() == QEvent.MouseButtonRelease and event.button() == Qt.LeftButton:
            self._drag_pos = None
            self._resize_mode = None
            self._resize_start_global = None
            self._resize_start_geom = None
            event.accept()
            return True
        if not self._pinned and event.type() == QEvent.MouseMove:
            if self._resize_mode == 'move' and self._drag_pos is not None:
                self.move(event.globalPos() - self._drag_pos)
                event.accept()
                return True
            elif self._resize_mode and self._resize_mode != 'move' and self._resize_start_global is not None and self._resize_start_geom is not None:
                dx = event.globalPos().x() - self._resize_start_global.x()
                dy = event.globalPos().y() - self._resize_start_global.y()
                g = self._resize_start_geom  # (x, y, w, h)
                
                # Изменение размера в 8 направлениях
                nx, ny, nw, nh = g[0], g[1], g[2], g[3]
                
                # Изменение по горизонтали
                if 'w' in self._resize_mode:  # Левый край
                    nx = g[0] + dx
                    nw = g[2] - dx
                elif 'e' in self._resize_mode:  # Правый край
                    nw = g[2] + dx
                
                # Изменение по вертикали
                if 'n' in self._resize_mode:  # Верхний край
                    ny = g[1] + dy
                    nh = g[3] - dy
                elif 's' in self._resize_mode:  # Нижний край
                    nh = g[3] + dy
                
                # Применить минимальные ограничения
                if nw < self._min_size:
                    if 'w' in self._resize_mode:
                        nx = g[0] + g[2] - self._min_size
                    nw = self._min_size
                if nh < self._min_size:
                    if 'n' in self._resize_mode:
                        ny = g[1] + g[3] - self._min_size
                    nh = self._min_size
                
                # Применить максимальные ограничения
                nw = min(OVERLAY_MAX_SIZE, nw)
                nh = min(OVERLAY_MAX_SIZE, nh)
                
                self.setGeometry(nx, ny, nw, nh)
                event.accept()
                return True
        if event.type() == QEvent.MouseMove:
            if not self._pinned and not self._resize_mode:
                # Конвертируем позицию из координат _label в координаты окна
                window_pos = self._label.mapToParent(event.pos())
                zone = self._hit_resize(window_pos)
                cursor = Qt.ArrowCursor
                if zone == 'nw' or zone == 'se':
                    cursor = Qt.SizeFDiagCursor
                elif zone == 'ne' or zone == 'sw':
                    cursor = Qt.SizeBDiagCursor
                elif zone == 'n' or zone == 's':
                    cursor = Qt.SizeVerCursor
                elif zone == 'e' or zone == 'w':
                    cursor = Qt.SizeHorCursor
                elif zone == 'move':
                    cursor = Qt.SizeAllCursor
                self._label.setCursor(cursor)
        return super().eventFilter(obj, event)

    def load_image(self, path):
        """Загрузить изображение из файла (PNG, JPEG, GIF, BMP, WebP и др.)."""
        path = os.path.normpath(os.path.abspath(path))
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError:
            return False
        if not data:
            return False

        # 1) QPixmap из байтов (наиболее прямой путь)
        self._pixmap = QPixmap()
        if self._pixmap.loadFromData(QByteArray(data)):
            return self._apply_loaded_pixmap(path)

        # 2) QImage из байтов (часто работает когда QPixmap не срабатывает)
        qimg = QImage()
        if qimg.loadFromData(QByteArray(data)):
            self._pixmap = QPixmap.fromImage(qimg)
            return self._apply_loaded_pixmap(path)

        # 3) OpenCV — надёжный fallback для любых путей и форматов
        if HAS_CV2:
            buf = np.frombuffer(data, dtype=np.uint8)
            arr = cv2.imdecode(buf, cv2.IMREAD_UNCHANGED)
            if arr is not None:
                h, w = arr.shape[0], arr.shape[1]
                if len(arr.shape) == 2:
                    arr = cv2.cvtColor(arr, cv2.COLOR_GRAY2RGB)
                    bpl = w * 3
                    fmt = QImage.Format_RGB888
                elif arr.shape[2] == 4:
                    arr = cv2.cvtColor(arr, cv2.COLOR_BGRA2RGBA)
                    bpl = w * 4
                    fmt = QImage.Format_RGBA8888
                else:
                    arr = cv2.cvtColor(arr, cv2.COLOR_BGR2RGB)
                    bpl = w * 3
                    fmt = QImage.Format_RGB888
                data_bytes = np.ascontiguousarray(arr).tobytes()
                qimg = QImage(data_bytes, w, h, bpl, fmt).copy()
                self._pixmap = QPixmap.fromImage(qimg)
                return self._apply_loaded_pixmap(path)

        # 4) Pillow — если установлен, тянет почти любые форматы
        if HAS_PIL:
            try:
                pil_img = PILImage.open(_io.BytesIO(data))
                pil_img = pil_img.convert("RGBA")
                arr = np.array(pil_img)
                h, w = arr.shape[0], arr.shape[1]
                bpl = w * 4
                data_bytes = np.ascontiguousarray(arr).tobytes()
                qimg = QImage(data_bytes, w, h, bpl, QImage.Format_RGBA8888).copy()
                self._pixmap = QPixmap.fromImage(qimg)
                return self._apply_loaded_pixmap(path)
            except Exception:
                pass

        return False

    def _apply_loaded_pixmap(self, path):
        """Применить уже загруженный self._pixmap: размеры, лейбл, закрепление."""
        self._last_image_path = path
        w, h = self._pixmap.width(), self._pixmap.height()

        if w > OVERLAY_MAX_SIZE or h > OVERLAY_MAX_SIZE:
            self._pixmap = self._pixmap.scaled(
                OVERLAY_MAX_SIZE, OVERLAY_MAX_SIZE,
                Qt.KeepAspectRatio, Qt.SmoothTransformation
            )
            w, h = self._pixmap.width(), self._pixmap.height()

        max_initial = 800
        if w > max_initial or h > max_initial:
            if w > h:
                target_w, target_h = max_initial, int(h * max_initial / w)
            else:
                target_w, target_h = int(w * max_initial / h), max_initial
            self.resize(target_w, target_h)
        else:
            self.resize(self._pixmap.size())

        self.setMinimumSize(1, 1)
        self._label.setPixmap(self._pixmap)
        self.set_pinned(False)
        return True

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if self._pixmap and not self._pixmap.isNull():
            # Масштабировать по размеру ОКНА, а не лейбла
            w, h = self.width(), self.height()
            aspect_mode = Qt.KeepAspectRatio if self._keep_aspect_ratio else Qt.IgnoreAspectRatio
            scaled = self._pixmap.scaled(w, h, aspect_mode, Qt.SmoothTransformation)
            self._label.setPixmap(scaled)
        self._update_border()

    def set_overlay_opacity(self, value):
        """value: 0.0 .. 1.0"""
        self._opacity = value
        self.setWindowOpacity(value)

    def set_pinned(self, pinned):
        """Закрепить = клики проходят сквозь окно."""
        self._pinned = pinned
        self._update_border()
        if HAS_WIN32 and self.isVisible():
            try:
                hwnd = int(self.winId())
                set_click_through(hwnd, pinned)
            except Exception:
                pass
    
    
    def _update_border(self):
        """Показать/скрыть рамку и маркеры в зависимости от режима закрепления."""
        if self._pinned:
            self._border_widget.hide()
            self._resize_indicator.hide()
            for handle in self._handles.values():
                handle.hide()
        else:
            w, h = self.width(), self.height()
            
            # Рамка
            self._border_widget.setGeometry(0, 0, w, h)
            self._border_widget.show()
            self._border_widget.raise_()
            
            # 8 маркеров изменения размера (квадратики по краям)
            hs = self._handle_size
            hw = hs  # Ширина маркера
            
            # Углы
            self._handles['nw'].setGeometry(-1, -1, hw, hw)  # Верхний левый
            self._handles['ne'].setGeometry(w - hw + 1, -1, hw, hw)  # Верхний правый
            self._handles['se'].setGeometry(w - hw + 1, h - hw + 1, hw, hw)  # Нижний правый
            self._handles['sw'].setGeometry(-1, h - hw + 1, hw, hw)  # Нижний левый
            
            # Стороны (по центру)
            self._handles['n'].setGeometry(w // 2 - hw // 2, -1, hw, hw)  # Верх
            self._handles['s'].setGeometry(w // 2 - hw // 2, h - hw + 1, hw, hw)  # Низ
            self._handles['w'].setGeometry(-1, h // 2 - hw // 2, hw, hw)  # Лево
            self._handles['e'].setGeometry(w - hw + 1, h // 2 - hw // 2, hw, hw)  # Право
            
            # Показать все маркеры
            for handle in self._handles.values():
                handle.show()
                handle.raise_()
            
            self._resize_indicator.hide()  # Больше не нужен
    

    def showEvent(self, event):
        super().showEvent(event)
        if HAS_WIN32:
            try:
                hwnd = int(self.winId())
                set_click_through(hwnd, self._pinned)
            except Exception:
                pass

    def get_state(self):
        """Состояние для сохранения: геометрия, пин, прозрачность, режим растягивания."""
        return {
            "x": self.x(), "y": self.y(),
            "width": self.width(), "height": self.height(),
            "pinned": self._pinned,
            "opacity": self._opacity,
            "keep_aspect_ratio": self._keep_aspect_ratio,
        }

    def set_state(self, state):
        """Восстановить геометрию и режим."""
        if "x" in state and "y" in state:
            self.move(state["x"], state["y"])
        if "width" in state and "height" in state:
            self.resize(state["width"], state["height"])
        if "pinned" in state:
            self.set_pinned(state["pinned"])
        if "opacity" in state:
            self.set_overlay_opacity(state["opacity"])
        if "keep_aspect_ratio" in state:
            self.set_keep_aspect_ratio(state["keep_aspect_ratio"])


class OutlineDialog(QDialog):
    """Диалог для автоматического рисования по контуру (управление мышью)."""
    
    def __init__(self, overlay, parent=None):
        super().__init__(parent)
        self._overlay = overlay
        self._original_pixmap = overlay._pixmap.copy() if overlay._pixmap else None
        self._picked_color = None
        self._tolerance = 30
        self._draw_speed = 20  # Скорость рисования (мс между точками) - БЫСТРЕЕ
        self._draw_accuracy = 3  # Точность упрощения контура (меньше = меньше точек)
        self._draw_jitter = 1  # Дрожание (±пиксели для имитации) - МЕНЬШЕ
        
        # Состояние рисования
        self._drawing = False
        self._draw_points = []
        self._draw_index = 0
        self._draw_timer = QTimer(self)
        self._draw_timer.timeout.connect(self._draw_next_point)
        
        self.setWindowTitle("🖱️ Автоматическое рисование по контуру")
        self.setMinimumWidth(550)
        self.setMinimumHeight(650)
        
        layout = QVBoxLayout(self)
        
        # Превью
        preview_group = QGroupBox("Превью")
        preview_layout = QVBoxLayout(preview_group)
        self._preview_label = QLabel()
        self._preview_label.setAlignment(Qt.AlignCenter)
        self._preview_label.setMinimumSize(450, 300)
        self._preview_label.setStyleSheet("background: #1a1d20; border: 2px solid #3d4148; border-radius: 6px;")
        self._preview_label.setScaledContents(False)
        self._preview_label.mousePressEvent = self._on_preview_click
        preview_layout.addWidget(self._preview_label)
        
        hint = QLabel("💡 Кликните на изображение, чтобы выбрать цвет для рисования по контуру")
        hint.setStyleSheet("color: #888; font-size: 10px;")
        hint.setWordWrap(True)
        preview_layout.addWidget(hint)
        layout.addWidget(preview_group)
        
        # Статус рисования
        self._status_label = QLabel("⏸️ Готов к работе")
        self._status_label.setAlignment(Qt.AlignCenter)
        self._status_label.setStyleSheet("""
            background: rgba(58, 90, 122, 0.3);
            color: #5a9fd4;
            font-size: 12px;
            font-weight: bold;
            padding: 8px;
            border-radius: 4px;
            margin: 4px 0;
        """)
        layout.addWidget(self._status_label)
        
        # Выбранный цвет
        color_group = QGroupBox("🎨 Выбранный цвет")
        color_layout = QHBoxLayout(color_group)
        self._color_display = QLabel()
        self._color_display.setFixedSize(60, 40)
        self._color_display.setStyleSheet("background: #666; border: 2px solid #888; border-radius: 4px;")
        color_layout.addWidget(self._color_display)
        self._color_label = QLabel("Кликните на изображение")
        self._color_label.setStyleSheet("color: #aaa;")
        color_layout.addWidget(self._color_label)
        color_layout.addStretch()
        layout.addWidget(color_group)
        
        # Настройки рисования
        settings_group = QGroupBox("⚙️ Параметры рисования")
        settings_layout = QVBoxLayout(settings_group)
        
        # Толерантность
        tolerance_layout = QVBoxLayout()
        tolerance_layout.addWidget(QLabel("🎯 Толерантность (чувствительность к оттенкам):"))
        tol_slider_layout = QHBoxLayout()
        self._tolerance_slider = QSlider(Qt.Horizontal)
        self._tolerance_slider.setRange(5, 100)
        self._tolerance_slider.setValue(30)
        self._tolerance_slider.valueChanged.connect(self._on_tolerance_changed)
        tol_slider_layout.addWidget(self._tolerance_slider)
        self._tolerance_label = QLabel("30")
        tol_slider_layout.addWidget(self._tolerance_label)
        tolerance_layout.addLayout(tol_slider_layout)
        settings_layout.addLayout(tolerance_layout)
        
        # Скорость рисования
        speed_layout = QVBoxLayout()
        speed_layout.addWidget(QLabel("⚡ Скорость рисования:"))
        speed_slider_layout = QHBoxLayout()
        self._speed_slider = QSlider(Qt.Horizontal)
        self._speed_slider.setRange(1, 100)
        self._speed_slider.setValue(20)
        self._speed_slider.valueChanged.connect(self._on_speed_changed)
        speed_slider_layout.addWidget(self._speed_slider)
        self._speed_label = QLabel("Быстро (20 мс)")
        speed_slider_layout.addWidget(self._speed_label)
        speed_layout.addLayout(speed_slider_layout)
        settings_layout.addLayout(speed_layout)
        
        # Точность (упрощение контура)
        accuracy_layout = QVBoxLayout()
        accuracy_layout.addWidget(QLabel("🎨 Точность линии (чем больше - тем плавнее):"))
        acc_slider_layout = QHBoxLayout()
        self._accuracy_slider = QSlider(Qt.Horizontal)
        self._accuracy_slider.setRange(1, 20)
        self._accuracy_slider.setValue(3)
        self._accuracy_slider.valueChanged.connect(self._on_accuracy_changed)
        acc_slider_layout.addWidget(self._accuracy_slider)
        self._accuracy_label = QLabel("Средняя (3)")
        acc_slider_layout.addWidget(self._accuracy_label)
        accuracy_layout.addLayout(acc_slider_layout)
        settings_layout.addLayout(accuracy_layout)
        
        # Дрожание
        jitter_layout = QVBoxLayout()
        jitter_layout.addWidget(QLabel("🌊 Дрожание (имитация руки человека):"))
        jit_slider_layout = QHBoxLayout()
        self._jitter_slider = QSlider(Qt.Horizontal)
        self._jitter_slider.setRange(0, 5)
        self._jitter_slider.setValue(1)
        self._jitter_slider.valueChanged.connect(self._on_jitter_changed)
        jit_slider_layout.addWidget(self._jitter_slider)
        self._jitter_label = QLabel("±1 px")
        jit_slider_layout.addWidget(self._jitter_label)
        jitter_layout.addLayout(jit_slider_layout)
        settings_layout.addLayout(jitter_layout)
        
        layout.addWidget(settings_group)
        
        # Кнопки действий
        action_layout = QVBoxLayout()
        
        self._btn_start = QPushButton("🖱️ Начать автоматическое рисование")
        self._btn_start.clicked.connect(self._start_drawing)
        self._btn_start.setEnabled(False)
        self._btn_start.setStyleSheet("""
            QPushButton {
                background: #2d7d32;
                border: 1px solid #4a8f4a;
                padding: 12px 24px;
                font-weight: bold;
                font-size: 14px;
            }
            QPushButton:hover:enabled {
                background: #3d8d42;
            }
            QPushButton:disabled {
                background: #2a2d30;
                border-color: #3d4148;
                color: #666;
            }
        """)
        action_layout.addWidget(self._btn_start)
        
        hint_draw = QLabel("💡 Нажмите Ctrl+C для остановки рисования")
        hint_draw.setStyleSheet("color: #888; font-size: 10px; margin-top: 4px;")
        hint_draw.setAlignment(Qt.AlignCenter)
        hint_draw.setWordWrap(True)
        action_layout.addWidget(hint_draw)
        
        layout.addLayout(action_layout)
        
        # Кнопки OK/Cancel
        buttons = QDialogButtonBox(QDialogButtonBox.Close)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        
        self._update_preview()
    
    def _update_preview(self):
        if not self._original_pixmap:
            return
        px = self._original_pixmap.scaled(
            self._preview_label.width() - 10,
            self._preview_label.height() - 10,
            Qt.KeepAspectRatio, Qt.SmoothTransformation
        )
        self._preview_label.setPixmap(px)
    
    def _on_preview_click(self, event):
        if not self._original_pixmap:
            return
        px = self._preview_label.pixmap()
        if not px:
            return
        
        # Координаты клика относительно превью
        x = event.pos().x()
        y = event.pos().y()
        
        # Масштаб превью относительно оригинала
        scale_x = self._original_pixmap.width() / px.width()
        scale_y = self._original_pixmap.height() / px.height()
        
        # Координаты на оригинальном изображении
        orig_x = int(x * scale_x)
        orig_y = int(y * scale_y)
        
        # Получить цвет пикселя
        img = self._original_pixmap.toImage()
        if 0 <= orig_x < img.width() and 0 <= orig_y < img.height():
            self._picked_color = QColor(img.pixel(orig_x, orig_y))
            self._color_display.setStyleSheet(
                f"background: {self._picked_color.name()}; border: 2px solid #888; border-radius: 4px;"
            )
            self._color_label.setText(
                f"RGB({self._picked_color.red()}, {self._picked_color.green()}, {self._picked_color.blue()})"
            )
            self._btn_start.setEnabled(True)
    
    
    def _on_tolerance_changed(self, val):
        self._tolerance = val
        self._tolerance_label.setText(str(val))
    
    def _on_speed_changed(self, value):
        self._draw_speed = value
        if value < 20:
            speed_text = "Очень быстро"
        elif value < 50:
            speed_text = "Быстро"
        elif value < 100:
            speed_text = "Средне"
        elif value < 150:
            speed_text = "Медленно"
        else:
            speed_text = "Очень медленно"
        self._speed_label.setText(f"{speed_text} ({value} мс)")
    
    def _on_accuracy_changed(self, value):
        self._draw_accuracy = value
        if value < 3:
            text = "Грубая"
        elif value < 7:
            text = "Средняя"
        elif value < 15:
            text = "Точная"
        else:
            text = "Очень точная"
        self._accuracy_label.setText(f"{text} ({value})")
    
    def _on_jitter_changed(self, value):
        self._draw_jitter = value
        self._jitter_label.setText(f"±{value} px")
    
    def _start_drawing(self):
        """Начать автоматическое рисование по контуру."""
        if self._drawing:
            self._stop_drawing()
            return
        
        if not HAS_CV2:
            QMessageBox.warning(self, "Ошибка", "OpenCV не установлен. Установите: pip install opencv-python")
            return
        
        if not self._picked_color or not self._original_pixmap:
            return
        
        if not HAS_WIN32:
            QMessageBox.warning(self, "Ошибка", "Требуется win32api для управления мышью")
            return
        
        # Найти контуры (БЕЗ рекурсивного вызова _start_drawing)
        success = self._find_contours()
        
        if not success or len(self._draw_points) == 0:
            return
        
        # Начать рисование
        self._drawing = True
        self._draw_index = 0
        self._btn_start.setText("⏸️ Остановить рисование (или Ctrl+C)")
        self._btn_start.setStyleSheet("""
            QPushButton {
                background: #7a2d2d;
                border: 1px solid #d45a5a;
                padding: 12px 24px;
                font-weight: bold;
                font-size: 14px;
            }
            QPushButton:hover {
                background: #8a3d3d;
            }
        """)
        self._status_label.setText(f"🖱️ Подготовка... переместите мышь на начальную точку")
        self._status_label.setStyleSheet("""
            background: rgba(45, 125, 50, 0.3);
            color: #4a8f4a;
            font-size: 12px;
            font-weight: bold;
            padding: 8px;
            border-radius: 4px;
            margin: 4px 0;
        """)
        
        # Переместить мышь на первую точку
        first_x, first_y = self._draw_points[0]
        win32api.SetCursorPos((first_x, first_y))
        
        # Небольшая задержка перед зажатием
        QTimer.singleShot(200, self._start_drawing_actual)
    
    def _find_contours(self):
        """Найти контуры для автоматического рисования."""
        try:
            # Конвертировать QPixmap в numpy array
            img = self._original_pixmap.toImage()
            width = img.width()
            height = img.height()
            ptr = img.bits()
            ptr.setsize(img.byteCount())
            arr = np.array(ptr).reshape(height, width, 4)  # RGBA
            
            # BGR для OpenCV
            bgr = cv2.cvtColor(arr, cv2.COLOR_RGBA2BGR)
            
            # Создать маску для выбранного цвета с толерантностью
            target = np.array([self._picked_color.blue(), self._picked_color.green(), self._picked_color.red()])
            lower = np.clip(target - self._tolerance, 0, 255).astype(np.uint8)
            upper = np.clip(target + self._tolerance, 0, 255).astype(np.uint8)
            
            mask = cv2.inRange(bgr, lower, upper)
            
            # Морфологические операции для очистки маски (убрать шум)
            kernel = np.ones((3, 3), np.uint8)
            mask = cv2.morphologyEx(mask, cv2.MORPH_CLOSE, kernel, iterations=2)
            mask = cv2.morphologyEx(mask, cv2.MORPH_OPEN, kernel, iterations=1)
            
            # Найти контуры
            contours, _ = cv2.findContours(mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_TC89_L1)
            
            if len(contours) == 0:
                QMessageBox.warning(self, "Ошибка", "Контуры не найдены! Попробуйте увеличить толерантность.")
                return False
            
            # Получить координаты оверлея на экране
            overlay_pos = self._overlay.pos()
            
            # Взять самый большой контур (основной объект)
            largest_contour = max(contours, key=cv2.contourArea)
            
            # УПРОСТИТЬ контур для плавной линии
            epsilon = self._draw_accuracy * 0.5
            simplified = cv2.approxPolyDP(largest_contour, epsilon, True)
            
            # Собрать точки для рисования + ЗАМКНУТЬ контур
            self._draw_points = []
            for point in simplified:
                px, py = int(point[0][0]), int(point[0][1])
                screen_x = overlay_pos.x() + px
                screen_y = overlay_pos.y() + py
                self._draw_points.append((screen_x, screen_y))
            
            # ЗАМКНУТЬ контур - вернуться к первой точке
            if len(self._draw_points) > 0:
                self._draw_points.append(self._draw_points[0])
            
            if len(self._draw_points) < 3:
                QMessageBox.warning(self, "Ошибка", "Слишком мало точек для обводки!")
                return False
            
            self._status_label.setText(f"✅ Найден контур, {len(self._draw_points)} точек для рисования")
            self._status_label.setStyleSheet("""
                background: rgba(45, 90, 122, 0.3);
                color: #5a9fd4;
                font-size: 12px;
                font-weight: bold;
                padding: 8px;
                border-radius: 4px;
                margin: 4px 0;
            """)
            
            return True
            
        except Exception as e:
            import traceback
            QMessageBox.critical(self, "Ошибка", f"Не удалось найти контуры:\n{str(e)}\n\n{traceback.format_exc()}")
            return False
    
    def _start_drawing_actual(self):
        """Зажать кнопку мыши и начать рисование."""
        if not self._drawing:
            return
        
        # ЗАЖАТЬ левую кнопку мыши ОДИН РАЗ
        win32api.mouse_event(win32con.MOUSEEVENTF_LEFTDOWN, 0, 0, 0, 0)
        
        self._status_label.setText(f"🖱️ Рисую... 1 / {len(self._draw_points)} точек")
        self._draw_index = 1  # Начинаем со второй точки (первая уже установлена)
        
        # Запустить таймер для движения по точкам
        self._draw_timer.start(self._draw_speed)
    
    def _draw_next_point(self):
        """Переместить мышь к следующей точке (кнопка УЖЕ зажата)."""
        if not self._drawing or self._draw_index >= len(self._draw_points):
            self._stop_drawing()
            return
        
        try:
            # Взять текущую и следующую точку
            current_x, current_y = self._draw_points[self._draw_index]
            
            # Добавить дрожание для имитации руки человека
            if self._draw_jitter > 0:
                jitter_x = random.randint(-self._draw_jitter, self._draw_jitter)
                jitter_y = random.randint(-self._draw_jitter, self._draw_jitter)
                current_x += jitter_x
                current_y += jitter_y
            
            # ПРОСТО ПЕРЕМЕСТИТЬ мышь (кнопка УЖЕ зажата, линия рисуется автоматически)
            win32api.SetCursorPos((int(current_x), int(current_y)))
            
            # Обновить статус
            self._draw_index += 1
            if self._draw_index % 5 == 0 or self._draw_index >= len(self._draw_points):
                progress = int(self._draw_index / len(self._draw_points) * 100)
                self._status_label.setText(f"🖱️ Рисую... {progress}% ({self._draw_index} / {len(self._draw_points)} точек)")
        
        except Exception as e:
            print(f"Ошибка при рисовании точки: {e}")
            self._stop_drawing()
    
    def _stop_drawing(self):
        """Остановить рисование."""
        if not self._drawing:
            return
        
        self._drawing = False
        self._draw_timer.stop()
        
        # ОТПУСТИТЬ левую кнопку мыши
        try:
            win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
        except:
            pass
        
        self._btn_start.setText("🖱️ Начать автоматическое рисование")
        self._btn_start.setStyleSheet("""
            QPushButton {
                background: #2d7d32;
                border: 1px solid #4a8f4a;
                padding: 12px 24px;
                font-weight: bold;
                font-size: 14px;
            }
            QPushButton:hover:enabled {
                background: #3d8d42;
            }
        """)
        
        if self._draw_index >= len(self._draw_points):
            self._status_label.setText("✅ Рисование завершено!")
            self._status_label.setStyleSheet("""
                background: rgba(45, 125, 50, 0.5);
                color: #4a8f4a;
                font-size: 12px;
                font-weight: bold;
                padding: 8px;
                border-radius: 4px;
                margin: 4px 0;
            """)
            QMessageBox.information(self, "Готово", f"Рисование завершено!\nНарисовано точек: {self._draw_index}")
        else:
            self._status_label.setText("⏸️ Рисование остановлено")
            self._status_label.setStyleSheet("""
                background: rgba(122, 74, 45, 0.3);
                color: #d49f5a;
                font-size: 12px;
                font-weight: bold;
                padding: 8px;
                border-radius: 4px;
                margin: 4px 0;
            """)
    
    def keyPressEvent(self, event):
        """Обработка Ctrl+C для остановки."""
        if event.key() == Qt.Key_C and event.modifiers() == Qt.ControlModifier:
            if self._drawing:
                self._stop_drawing()
                event.accept()
                return
        super().keyPressEvent(event)


class SettingsDialog(QDialog):
    """Окно настроек: превью картинки, позиция, размер, прозрачность, закрепление."""

    def __init__(self, overlay, parent=None):
        super().__init__(parent)
        self._overlay = overlay
        self.setWindowTitle("Настройки — Draww")
        self.setMinimumWidth(400)
        self.setObjectName("settingsWidget")
        self.setWindowFlags(self.windowFlags() & ~Qt.WindowContextHelpButtonHint)

        layout = QVBoxLayout(self)

        # Превью и загрузка
        preview_group = QGroupBox("🖼  Изображение")
        preview_layout = QVBoxLayout(preview_group)
        
        # Превью картинки
        self._preview_label = QLabel()
        self._preview_label.setAlignment(Qt.AlignCenter)
        self._preview_label.setMinimumSize(240, 150)
        self._preview_label.setMaximumHeight(200)
        self._preview_label.setStyleSheet("background: #1a1d20; border: 1px solid #3d4148; border-radius: 6px;")
        self._preview_label.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Fixed)
        self._preview_opacity = QGraphicsOpacityEffect(self._preview_label)
        self._preview_label.setGraphicsEffect(self._preview_opacity)
        preview_layout.addWidget(self._preview_label)
        
        # Кнопка загрузки
        buttons_row = QHBoxLayout()
        self._btn_load = QPushButton("📂 Загрузить изображение...")
        self._btn_load.clicked.connect(self._on_load_image)
        self._btn_load.setStyleSheet("""
            QPushButton {
                background: #3a5a7a;
                border: 1px solid #5a9fd4;
                padding: 8px 16px;
                font-weight: bold;
            }
            QPushButton:hover {
                background: #4a6a8a;
            }
        """)
        buttons_row.addWidget(self._btn_load)
        
        self._btn_outline = QPushButton("🎨 Обводка области...")
        self._btn_outline.clicked.connect(self._on_outline_tool)
        self._btn_outline.setStyleSheet("""
            QPushButton {
                background: #5a3a7a;
                border: 1px solid #9a6fd4;
                padding: 8px 16px;
                font-weight: bold;
            }
            QPushButton:hover {
                background: #6a4a8a;
            }
        """)
        buttons_row.addWidget(self._btn_outline)
        preview_layout.addLayout(buttons_row)
        
        # Отображение текущего размера
        self._label_current_size = QLabel()
        self._label_current_size.setAlignment(Qt.AlignCenter)
        self._label_current_size.setStyleSheet(
            "color: #7eb8da; font-size: 12px; font-weight: bold; "
            "background: rgba(58, 90, 122, 0.2); padding: 6px; border-radius: 4px; margin-top: 4px;"
        )
        preview_layout.addWidget(self._label_current_size)
        
        hint_preview = QLabel("💡 Откройте оверлей — увидите 8 белых квадратиков-маркеров (как в Photoshop). Тяните за них!")
        hint_preview.setWordWrap(True)
        hint_preview.setStyleSheet("color: #888; font-size: 10px; margin-top: 4px;")
        preview_layout.addWidget(hint_preview)
        layout.addWidget(preview_group)

        # Позиция и размер - точное управление
        pos_size = QGroupBox("📐 Точное положение и размер")
        pos_layout = QGridLayout(pos_size)
        pos_layout.setColumnStretch(1, 1)
        pos_layout.setColumnStretch(3, 1)
        
        # X и Y позиция
        pos_layout.addWidget(QLabel("X (лево):"), 0, 0)
        self._spin_x = QSpinBox()
        self._spin_x.setRange(-9999, 9999)
        self._spin_x.setSuffix(" px")
        self._spin_x.setButtonSymbols(QSpinBox.UpDownArrows)
        self._spin_x.valueChanged.connect(self._on_user_edit)
        pos_layout.addWidget(self._spin_x, 0, 1)
        
        pos_layout.addWidget(QLabel("Y (верх):"), 0, 2)
        self._spin_y = QSpinBox()
        self._spin_y.setRange(-9999, 9999)
        self._spin_y.setSuffix(" px")
        self._spin_y.setButtonSymbols(QSpinBox.UpDownArrows)
        self._spin_y.valueChanged.connect(self._on_user_edit)
        pos_layout.addWidget(self._spin_y, 0, 3)
        
        # Ширина и высота
        pos_layout.addWidget(QLabel("Ширина:"), 1, 0)
        self._spin_w = QSpinBox()
        self._spin_w.setRange(1, OVERLAY_MAX_SIZE)
        self._spin_w.setSuffix(" px")
        self._spin_w.setButtonSymbols(QSpinBox.UpDownArrows)
        self._spin_w.valueChanged.connect(self._on_user_edit)
        pos_layout.addWidget(self._spin_w, 1, 1)
        
        pos_layout.addWidget(QLabel("Высота:"), 1, 2)
        self._spin_h = QSpinBox()
        self._spin_h.setRange(1, OVERLAY_MAX_SIZE)
        self._spin_h.setSuffix(" px")
        self._spin_h.setButtonSymbols(QSpinBox.UpDownArrows)
        self._spin_h.valueChanged.connect(self._on_user_edit)
        pos_layout.addWidget(self._spin_h, 1, 3)
        
        # Текущий размер как справка
        size_info = QLabel()
        size_info.setText("💡 Вводите значения напрямую для точного позиционирования")
        size_info.setStyleSheet(
            "font-size: 10px; color: #5a9fd4; padding: 6px; "
            "background: rgba(58, 90, 122, 0.2); border-radius: 4px; margin-top: 4px;"
        )
        size_info.setWordWrap(True)
        size_info.setAlignment(Qt.AlignCenter)
        pos_layout.addWidget(size_info, 2, 0, 1, 4)
        
        layout.addWidget(pos_size)

        # Прозрачность
        opacity_group = QGroupBox("Прозрачность")
        opacity_layout = QVBoxLayout(opacity_group)
        self._slider_opacity = QSlider(Qt.Horizontal)
        self._slider_opacity.setRange(5, 100)
        self._slider_opacity.setValue(100)
        self._slider_opacity.valueChanged.connect(self._on_opacity_slider)
        self._label_opacity = QLabel("100 %")
        opacity_layout.addWidget(self._slider_opacity)
        opacity_layout.addWidget(self._label_opacity)
        layout.addWidget(opacity_group)

        # Закрепление: чекбокс
        pin_group = QGroupBox("📌 Закрепление")
        pin_layout = QVBoxLayout(pin_group)
        
        self._check_pinned = QCheckBox("🔒 Закрепить (клики проходят сквозь)")
        self._check_pinned.setToolTip("Когда включено — клики проходят сквозь картинку к окнам ниже")
        self._check_pinned.clicked.connect(self._on_pin_toggled)
        self._check_pinned.setStyleSheet("""
            QCheckBox {
                font-size: 13px;
                font-weight: bold;
                padding: 8px;
            }
            QCheckBox::indicator {
                width: 20px;
                height: 20px;
            }
        """)
        pin_layout.addWidget(self._check_pinned)
        
        layout.addWidget(pin_group)

        # Режим растягивания - УБРАНО

        # Подсказка по хоткеям
        hotkey_box = QGroupBox("⌨️  Горячие клавиши")
        hotkey_layout = QVBoxLayout(hotkey_box)
        hotkey_hint = QLabel(
            "• Ctrl+Shift+O — показать/скрыть оверлей\n"
            "• Ctrl+Shift+P — переключить закрепление\n"
            "• Ctrl+Shift+S — открыть настройки"
        )
        hotkey_hint.setStyleSheet("color: #aaa; font-size: 10px;")
        hotkey_layout.addWidget(hotkey_hint)
        layout.addWidget(hotkey_box)

        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Apply | QDialogButtonBox.Cancel
        )
        apply_btn = buttons.button(QDialogButtonBox.Apply)
        apply_btn.setText("Применить")
        buttons.accepted.connect(self._apply_and_maybe_close)
        buttons.rejected.connect(self.reject)
        apply_btn.clicked.connect(self._apply_only)
        layout.addWidget(buttons)

        self._live_block = False
        self._user_editing = False
        self._spin_x.valueChanged.connect(self._on_user_edit)
        self._spin_y.valueChanged.connect(self._on_user_edit)
        self._spin_w.valueChanged.connect(self._on_user_edit)
        self._spin_h.valueChanged.connect(self._on_user_edit)
        self._slider_opacity.valueChanged.connect(self._on_opacity_slider)
        self._slider_opacity.valueChanged.connect(self._on_user_edit)
        self._slider_opacity.valueChanged.connect(self._update_preview_opacity)
        
        self._on_load_callback = None

        self._sync_timer = QTimer(self)
        self._sync_timer.timeout.connect(self._sync_from_overlay)
        self._sync_timer.setInterval(350)
        
        self._user_edit_timer = QTimer(self)
        self._user_edit_timer.timeout.connect(self._end_user_edit)
        self._user_edit_timer.setSingleShot(True)

        self._load_from_overlay()
        self._update_preview()

    def showEvent(self, event):
        super().showEvent(event)
        self._load_from_overlay()
        self._sync_timer.start()

    def hideEvent(self, event):
        self._sync_timer.stop()
        super().hideEvent(event)

    def _on_opacity_slider(self, val):
        self._label_opacity.setText(f"{val} %")

    def _on_load_image(self):
        if self._on_load_callback:
            path = self._on_load_callback()
            if path:
                self._update_preview()
    
    def _on_outline_tool(self):
        """Открыть инструмент обводки области."""
        if not self._overlay._pixmap or self._overlay._pixmap.isNull():
            QMessageBox.warning(self, "Нет изображения", "Сначала загрузите изображение!")
            return
        
        dialog = OutlineDialog(self._overlay, self)
        if dialog.exec_() == QDialog.Accepted:
            self._update_preview()

    def _on_pin_toggled(self, checked):
        """Переключение закрепления через чекбокс."""
        self._live_block = True
        self._overlay.set_pinned(checked)
        self._live_block = False
    

    def _update_pin_status(self):
        """Обновить состояние чекбокса закрепления."""
        self._check_pinned.setChecked(self._overlay._pinned)

    def _update_preview(self):
        if self._overlay._pixmap is None or self._overlay._pixmap.isNull():
            self._preview_label.clear()
            self._preview_label.setText("Нет изображения")
            return
        self._preview_label.setText("")
        px = self._overlay._pixmap.scaled(
            220, 160, Qt.KeepAspectRatio, Qt.SmoothTransformation
        )
        self._preview_label.setPixmap(px)
        self._update_preview_opacity()

    def _update_preview_opacity(self):
        self._preview_opacity.setOpacity(self._slider_opacity.value() / 100.0)
    
    def _update_size_label(self):
        """Обновить лейбл с текущим размером."""
        w = self._overlay.width()
        h = self._overlay.height()
        self._label_current_size.setText(f"Текущий размер: {w} × {h} пикселей")

    def _on_user_edit(self):
        """Вызывается при изменении spinbox/slider пользователем."""
        if self._live_block:
            return
        self._user_editing = True
        self._user_edit_timer.start(2000)  # 2 секунды тишины перед возобновлением синхронизации
        self._apply_to_overlay()
        self._update_size_label()
    
    def _end_user_edit(self):
        """Завершить режим редактирования пользователем."""
        self._user_editing = False

    def _sync_from_overlay(self):
        if not self.isVisible() or self._live_block or self._user_editing:
            return
        self._live_block = True
        self._spin_x.setValue(self._overlay.x())
        self._spin_y.setValue(self._overlay.y())
        self._spin_w.setValue(self._overlay.width())
        self._spin_h.setValue(self._overlay.height())
        self._slider_opacity.setValue(int(round(self._overlay._opacity * 100)))
        self._label_opacity.setText(f"{self._slider_opacity.value()} %")
        self._update_pin_status()
        self._update_size_label()
        self._live_block = False

    def _load_from_overlay(self):
        self._live_block = True
        self._spin_x.setValue(self._overlay.x())
        self._spin_y.setValue(self._overlay.y())
        self._spin_w.setValue(self._overlay.width())
        self._spin_h.setValue(self._overlay.height())
        self._slider_opacity.setValue(int(round(self._overlay._opacity * 100)))
        self._label_opacity.setText(f"{self._slider_opacity.value()} %")
        self._update_pin_status()
        self._update_size_label()
        self._live_block = False
        self._update_preview()

    def _apply_only(self):
        self._apply_to_overlay()

    def _apply_and_maybe_close(self):
        self._apply_to_overlay()
        self.accept()

    def _apply_to_overlay(self):
        x = self._spin_x.value()
        y = self._spin_y.value()
        w = self._spin_w.value()
        h = self._spin_h.value()
        self._overlay.setGeometry(x, y, w, h)
        self._overlay.set_overlay_opacity(self._slider_opacity.value() / 100.0)
        self._update_pin_status()


def make_tray_icon():
    """Простая иконка для трея (картинка в рамке)."""
    from PyQt5.QtGui import QPixmap, QPainter, QBrush, QPen
    from PyQt5.QtCore import QRect
    px = QPixmap(64, 64)
    px.fill(Qt.transparent)
    p = QPainter(px)
    p.setRenderHint(QPainter.Antialiasing)
    p.setBrush(QBrush(QColor(100, 140, 200)))
    p.setPen(QPen(QColor(60, 100, 160), 2))
    p.drawRoundedRect(4, 4, 56, 56, 8, 8)
    p.setPen(Qt.NoPen)
    p.setBrush(QBrush(QColor(255, 255, 255, 180)))
    p.drawRect(12, 12, 40, 30)
    p.end()
    return QIcon(px)


class HotkeyReceiver(QWidget):
    """Невидимое окно для приёма глобальных хоткеев (Windows)."""

    def __init__(self, on_toggle_visible, on_toggle_pin, on_settings):
        super().__init__()
        self._on_toggle_visible = on_toggle_visible
        self._on_toggle_pin = on_toggle_pin
        self._on_settings = on_settings
        self.setWindowFlags(Qt.Tool | Qt.WindowStaysOnTopHint)
        self.resize(1, 1)
        self._registered = False

    def register_hotkeys(self):
        if not HAS_WIN32:
            return
        try:
            import win32api
            # Ctrl+Shift+O — показать/скрыть
            win32api.RegisterHotKey(int(self.winId()), HOTKEY_TOGGLE_VISIBLE,
                                    win32con.MOD_CONTROL | win32con.MOD_SHIFT, ord('O'))
            # Ctrl+Shift+P — закрепить/открепить
            win32api.RegisterHotKey(int(self.winId()), HOTKEY_TOGGLE_PIN,
                                    win32con.MOD_CONTROL | win32con.MOD_SHIFT, ord('P'))
            # Ctrl+Shift+S — настройки
            win32api.RegisterHotKey(int(self.winId()), HOTKEY_SETTINGS,
                                    win32con.MOD_CONTROL | win32con.MOD_SHIFT, ord('S'))
            self._registered = True
        except Exception:
            pass

    def unregister_hotkeys(self):
        if not HAS_WIN32 or not self._registered:
            return
        try:
            import win32api
            win32api.UnregisterHotKey(int(self.winId()), HOTKEY_TOGGLE_VISIBLE)
            win32api.UnregisterHotKey(int(self.winId()), HOTKEY_TOGGLE_PIN)
            win32api.UnregisterHotKey(int(self.winId()), HOTKEY_SETTINGS)
        except Exception:
            pass

    def nativeEvent(self, eventType, message):
        if HAS_WIN32 and eventType == QByteArray(b"windows_generic_MSG"):
            try:
                import ctypes
                from ctypes import wintypes
                class MSG(ctypes.Structure):
                    _fields_ = [
                        ("hwnd", wintypes.HWND),
                        ("message", wintypes.UINT),
                        ("wParam", wintypes.WPARAM),
                        ("lParam", wintypes.LPARAM),
                        ("time", wintypes.DWORD),
                        ("pt", wintypes.POINT),
                    ]
                ptr = ctypes.c_void_p(int(message))
                msg = ctypes.cast(ptr, ctypes.POINTER(MSG)).contents
                if msg.message == WM_HOTKEY:
                    hid = msg.wParam
                    if hid == HOTKEY_TOGGLE_VISIBLE:
                        self._on_toggle_visible()
                    elif hid == HOTKEY_TOGGLE_PIN:
                        self._on_toggle_pin()
                    elif hid == HOTKEY_SETTINGS:
                        self._on_settings()
                    return True, 0
            except Exception:
                pass
        return super().nativeEvent(eventType, message)


APP_STYLE = """
    QDialog, QWidget#settingsWidget {
        background: qlineargradient(x1:0, y1:0, x2:0, y2:1,
                                    stop:0 #2d2f32, stop:1 #25272a);
        color: #e0e0e0;
    }
    QGroupBox {
        font-weight: bold;
        font-size: 12px;
        border: 2px solid #3d4148;
        border-radius: 8px;
        margin-top: 12px;
        padding-top: 12px;
        background: rgba(45, 47, 50, 0.4);
    }
    QGroupBox::title {
        subcontrol-origin: margin;
        left: 14px;
        padding: 0 8px;
        color: #7eb8da;
        font-size: 13px;
    }
    QLabel {
        color: #d0d0d0;
    }
    QSlider::groove:horizontal {
        height: 8px;
        background: qlineargradient(x1:0, y1:0, x2:1, y2:0,
                                    stop:0 #2a2d30, stop:1 #3d4148);
        border: 1px solid #1a1c1f;
        border-radius: 4px;
    }
    QSlider::handle:horizontal {
        width: 18px;
        height: 18px;
        margin: -6px 0;
        background: qradialgradient(cx:0.5, cy:0.5, radius:0.5,
                                   fx:0.3, fy:0.3,
                                   stop:0 #7eb8da, stop:1 #5a9fd4);
        border: 2px solid #4a8fc4;
        border-radius: 9px;
    }
    QSlider::handle:horizontal:hover {
        background: qradialgradient(cx:0.5, cy:0.5, radius:0.5,
                                   fx:0.3, fy:0.3,
                                   stop:0 #9eccec, stop:1 #7eb8da);
        border-color: #6ab0e4;
    }
    QSpinBox {
        padding: 6px 10px;
        border: 2px solid #3d4148;
        border-radius: 5px;
        background: qlineargradient(x1:0, y1:0, x2:0, y2:1,
                                    stop:0 #3a3c3f, stop:1 #2f3133);
        color: #e8e8e8;
        min-width: 90px;
        font-size: 11px;
        selection-background-color: #5a9fd4;
    }
    QSpinBox:focus {
        border-color: #5a9fd4;
        background: #35373b;
    }
    QSpinBox::up-button, QSpinBox::down-button {
        width: 18px;
        border: none;
        background: transparent;
    }
    QSpinBox::up-button:hover, QSpinBox::down-button:hover {
        background: #4a4f56;
    }
    QPushButton {
        background: qlineargradient(x1:0, y1:0, x2:0, y2:1,
                                    stop:0 #4a4f56, stop:1 #3d4148);
        border: 2px solid #5a9fd4;
        border-radius: 6px;
        padding: 8px 18px;
        color: #e8e8e8;
        font-weight: bold;
        font-size: 11px;
    }
    QPushButton:hover {
        background: qlineargradient(x1:0, y1:0, x2:0, y2:1,
                                    stop:0 #5a6570, stop:1 #4a4f56);
        border-color: #7eb8da;
    }
    QPushButton:pressed {
        background: qlineargradient(x1:0, y1:0, x2:0, y2:1,
                                    stop:0 #5a9fd4, stop:1 #4a8fc4);
        border-color: #8ec0e8;
        color: #1a1c1f;
    }
    QPushButton:disabled {
        background: #35373b;
        border-color: #2a2d30;
        color: #606060;
    }
"""


def run():
    app = QApplication(sys.argv)
    app.setApplicationName("Draww")
    app.setApplicationDisplayName("Draww")
    app.setQuitOnLastWindowClosed(False)
    app.setStyle("Fusion")
    app.setStyleSheet(APP_STYLE)

    overlay = OverlayWindow()
    overlay.set_overlay_opacity(1.0)
    overlay.set_pinned(True)

    # Окно настроек по требованию
    settings_dialog = None

    def open_image():
        path, _ = QFileDialog.getOpenFileName(
            overlay, "Выберите изображение", "",
            "Все изображения (*.png *.jpg *.jpeg *.gif *.bmp *.webp *.tiff *.tif *.ico);;"
            "PNG (*.png);;JPEG (*.jpg *.jpeg);;GIF (*.gif);;BMP (*.bmp);;WebP (*.webp);;Все файлы (*.*)"
        )
        if path and overlay.load_image(path):
            overlay.show()
            return path
        elif path:
            QMessageBox.warning(overlay, "Ошибка", "Не удалось загрузить изображение.")
        return None

    def show_settings():
        nonlocal settings_dialog
        if settings_dialog is None:
            settings_dialog = SettingsDialog(overlay)
            settings_dialog._on_load_callback = open_image
        settings_dialog._load_from_overlay()
        settings_dialog.show()
        settings_dialog.raise_()
        settings_dialog.activateWindow()

    def toggle_visible():
        if overlay.isVisible():
            overlay.hide()
        else:
            if overlay._pixmap and not overlay._pixmap.isNull():
                overlay.show()
            else:
                open_image()

    def toggle_pin():
        overlay.set_pinned(not overlay._pinned)

    # Трей
    tray = QSystemTrayIcon(make_tray_icon(), overlay)
    tray.setToolTip("Draww — оверлей изображения\nCtrl+Shift+O — показать/скрыть\nCtrl+Shift+P — закрепить\nCtrl+Shift+S — настройки")
    menu = QMenu()
    a_open = menu.addAction("Открыть изображение...")
    a_open.triggered.connect(open_image)
    a_settings = menu.addAction("Настройки...")
    a_settings.triggered.connect(show_settings)
    a_show = menu.addAction("Показать / Скрыть")
    a_show.triggered.connect(toggle_visible)
    a_pin = menu.addAction("Закрепить / Открепить")
    a_pin.triggered.connect(toggle_pin)
    menu.addSeparator()
    a_quit = menu.addAction("Выход")
    a_quit.triggered.connect(app.quit)
    tray.setContextMenu(menu)
    tray.activated.connect(lambda reason: (
        show_settings() if reason == QSystemTrayIcon.DoubleClick else None
    ))
    tray.show()

    # Глобальные хоткеи: скрытое окно (должно быть показано, чтобы иметь HWND)
    hotkey_win = HotkeyReceiver(toggle_visible, toggle_pin, show_settings)
    hotkey_win.move(-10000, -10000)
    hotkey_win.show()
    hotkey_win.register_hotkeys()

    # НЕ загружать изображение автоматически - каждая сессия начинается с чистого листа
    from PyQt5.QtCore import QSettings
    settings = QSettings("Draww", "Draww")
    # Инициализация без изображения
    overlay.resize(400, 300)
    overlay.move(100, 100)
    # ВАЖНО: Разрешить свободное изменение размера
    overlay.setMinimumSize(1, 1)
    overlay.setMaximumSize(OVERLAY_MAX_SIZE, OVERLAY_MAX_SIZE)

    def save_state():
        # НЕ сохраняем путь к изображению - каждая сессия начинается с чистого листа
        s = overlay.get_state()
        settings.setValue("overlayX", s["x"])
        settings.setValue("overlayY", s["y"])
        settings.setValue("overlayW", s["width"])
        settings.setValue("overlayH", s["height"])
        settings.setValue("pinned", s["pinned"])
        settings.setValue("opacity", s["opacity"])
        settings.setValue("keepAspectRatio", s["keep_aspect_ratio"])

    # Сохранять при закрытии
    def on_quit():
        hotkey_win.unregister_hotkeys()
        save_state()
    app.aboutToQuit.connect(on_quit)

    sys.exit(app.exec_())


if __name__ == "__main__":
    run()
