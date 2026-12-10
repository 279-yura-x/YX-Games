import sys
import time
import json
import os
import math
import random
import webbrowser
import threading
import requests
import difflib
import re
from tkinter import *
from tkinter import ttk
from tkinter.filedialog import askopenfilename, asksaveasfilename
from tkinter.messagebox import showerror, showinfo, askyesno, showwarning 
from tkinter.simpledialog import askstring
from tkinter.colorchooser import askcolor
from itertools import product
from PIL import Image as PILImage, ImageTk, ImageDraw

class BioApp:
    def __init__(self, root):
        self.root = root
        self.root.title("BioGenio — рабочее место гениев")
        self.root.geometry("1100x700")  # Немного увеличили ширину для удобства трех панелей
        
        self.style = ttk.Style()
        try:
            self.style.theme_use('clam')
        except Exception:
            pass
        
        self.style.configure("TNotebook.Tab", foreground="black", padding=[8, 4])
        self.style.configure("Mint.TButton", background="#e1f5fe", foreground="black")
        self.style.configure("Orange.TButton", background="#ffe0b2", foreground="black")
        self.style.configure("Gray.TButton", background="#f5f5f5", foreground="black")
        
        # Базовые параметры рисования и холста
        self.brush_color = "black"
        self.brush_size = 3
        self.last_x = None
        self.last_y = None
        self.canvas_width = 600
        self.canvas_height = 600
        self.image_bg = "white"
        
        # Переменные для зума и панорамирования
        self.zoom_level = 1.0
        self.pan_x = 0
        self.pan_y = 0
        
        self.pil_img = PILImage.new("RGB", (self.canvas_width, self.canvas_height), self.image_bg)
        self.draw = ImageDraw.Draw(self.pil_img)
        
        # Интерактивная доска: новые структуры данных
        self.board_elements = {}     # ID карточки -> словарь параметров (тип, текст/путь, x, y, rect_id, child_id)
        self.board_connections = []  # список связей: (id_from, id_to, line_id)
        self.board_objects = []      # Ссылки на картинки (Photoimage), чтобы их не удалял сборщик мусора
        self.linking_source = None   # Переменная для хранения источника связи
        self.horror_active = False
        self.player_name = ""
        self.player_gender = "М"
        self.player_rank = "Научный сотрудник низшего ранга"
        self.karasin_unlocked = False
        self.awaiting_yupk_password = False
        self.is_verified_yupk = False

        self.board_zoom = 1.0
        self.board_pan_start = {"x": 0, "y": 0}
        self.is_board_panning = False

        # Состояния перетаскивания (Drag & Drop)
        self.drag_data = {"x": 0, "y": 0, "item": None}
        
        # Цветовая палитра доски по умолчанию
        self.board_bg = "#fcfbf7"
        self.card_bg = "#ffecb3"
        self.card_outline = "#ffd54f"
        self.card_fg = "#2b1115"
        self.line_color = "#555555"
        
        # Хранилище объектов интерактивной доски (чтобы не удалялись сборщиком мусора)
        self.board_objects = []
        # Предварительная инициализация текстовых виджетов для предотвращения AttributeError в темах
        self.text_area = None
        self.cross_result = None
        self.tax_display = None
        self.blood_result = None
        self.calc_output = None
        self.gamete_result = None
        self.rafeno_result = None
        self.seq_result = None
        self.formula_display = None

        self.db_filename = "bio_dict.json"
        self.load_dictionary()
        
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill=BOTH, expand=True)
        
        self.create_notepad_tab()
        self.create_genetics_tab()
        self.create_dictionary_tab()
        self.create_calculator_tab()
        self.create_settings_tab()
        self.create_ameba_tab()
        
        # Глобальные биндинги копирования/вставки
        def global_paste(event):
            try:
                text = self.root.clipboard_get()
                widget = event.widget
                if isinstance(widget, Text):
                    try: widget.delete("sel.first", "sel.last")
                    except Exception: pass
                    widget.insert(INSERT, text)
                elif isinstance(widget, Entry):
                    try: widget.delete("sel.first", "sel.last")
                    except Exception: pass
                    widget.insert(INSERT, text)
            except Exception:
                pass
            return "break"

        def global_copy(event):
            try:
                widget = event.widget
                if isinstance(widget, Text) or isinstance(widget, Entry):
                    text = widget.get("sel.first", "sel.last")
                self.root.clipboard_clear()
                self.root.clipboard_append(text)
            except Exception:
                pass
            return "break"
        
        for sequence in ["<Control-v>", "<Control-V>", "<Control-м>", "<Control-М>"]:
            self.root.bind_class("Text", sequence, global_paste)
            self.root.bind_class("Entry", sequence, global_paste)
        for sequence in ["<Control-c>", "<Control-C>", "<Control-с>", "<Control-С>"]:
            self.root.bind_class("Text", sequence, global_copy)
            self.root.bind_class("Entry", sequence, global_copy)

    def create_notepad_tab(self):
        notepad_frame = ttk.Frame(self.notebook)
        self.notebook.add(notepad_frame, text="Блокнот")
        
        self.notepad_paned = ttk.PanedWindow(notepad_frame, orient=HORIZONTAL)
        self.notepad_paned.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # 1. Текстовые заметки
        text_frame = ttk.LabelFrame(self.notepad_paned, text="Текстовые заметки")
        self.notepad_paned.add(text_frame, weight=1)
        btn_bar = ttk.Frame(text_frame)
        btn_bar.pack(fill=X, padx=5, pady=5)
        
        self.btn_open = ttk.Button(btn_bar, text="Открыть", command=self.open_file, style="Mint.TButton")
        self.btn_open.pack(side=LEFT, padx=2)
        self.btn_save = ttk.Button(btn_bar, text="Сохранить", command=self.save_file, style="Orange.TButton")
        self.btn_save.pack(side=LEFT, padx=2)
        
        self.btn_formula = ttk.Button(btn_bar, text="🧪 Формула", command=self.convert_selection_to_formula, style="Mint.TButton")
        self.btn_formula.pack(side=RIGHT, padx=2)

        note_txt_container = ttk.Frame(text_frame)
        note_txt_container.pack(fill=BOTH, expand=True, padx=5, pady=5)
        note_scroll = ttk.Scrollbar(note_txt_container)
        note_scroll.pack(side=RIGHT, fill=Y)
        self.text_area = Text(note_txt_container, wrap=WORD, font=("Courier New", 18), yscrollcommand=note_scroll.set)
        self.text_area.pack(fill=BOTH, expand=True)
        note_scroll.config(command=self.text_area.yview)
        
        # 2. Био-Холст
        draw_frame = ttk.LabelFrame(self.notepad_paned, text="Био-Холст (Зум: Колесико, Панорама: ПКМ)")
        self.notepad_paned.add(draw_frame, weight=1)
        
        tool_bar = ttk.Frame(draw_frame)
        tool_bar.pack(fill=X, padx=5, pady=5)
        
        self.btn_palette = Button(tool_bar, text="🌈 Спектр цветов", font=("Arial", 9, "bold"), bg="#f5f5f5")
        def choose_infinite_color():
            color = askcolor(title="Выберите любой биологический пигмент")[1]
            if color:
                self.set_color(color)
                self.btn_palette.config(background=color)
        self.btn_palette.config(command=choose_infinite_color)
        self.btn_palette.pack(side=LEFT, padx=5)
        
        self.btn_eraser = ttk.Button(tool_bar, text="Ластик", command=lambda: self.set_color(self.image_bg), style="Gray.TButton")
        self.btn_eraser.pack(side=LEFT, padx=2)
        self.btn_clear = ttk.Button(tool_bar, text="Очистить", command=self.clear_canvas, style="Gray.TButton")
        self.btn_clear.pack(side=LEFT, padx=2)
        
        ttk.Label(tool_bar, text=" Size:").pack(side=LEFT, padx=2)
        self.brush_slider = ttk.Scale(tool_bar, from_=1, to=20, value=3, orient=HORIZONTAL, command=self.update_brush_size)
        self.brush_slider.pack(side=LEFT, padx=2)
        
        self.brush_value_label = ttk.Label(tool_bar, text="3")
        self.brush_value_label.pack(side=LEFT, padx=5)
        
        self.btn_open_canvas = ttk.Button(tool_bar, text="📂 Открыть рисунок", command=self.open_canvas, style="Mint.TButton")
        self.btn_open_canvas.pack(side=LEFT, padx=2)
        
        self.btn_save_canvas = ttk.Button(tool_bar, text="💾 Сохранить рисунок", command=self.save_canvas, style="Orange.TButton")
        self.btn_save_canvas.pack(side=LEFT, padx=2)

        self.canvas = Canvas(draw_frame, bg=self.image_bg, highlightthickness=1, highlightbackground="gray")
        self.canvas.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        self.canvas.bind("<Button-1>", self.start_paint)
        self.canvas.bind("<B1-Motion>", self.paint)
        self.canvas.bind("<ButtonRelease-1>", self.reset_paint)
        self.canvas.bind("<MouseWheel>", self.zoom_canvas)
        self.canvas.bind("<Button-4>", lambda e: self.zoom_canvas(e, 1))
        self.canvas.bind("<Button-5>", lambda e: self.zoom_canvas(e, -1))
        self.canvas.bind("<Button-3>", self.start_pan)
        self.canvas.bind("<B3-Motion>", self.pan_motion)
        
        # 3. Интерактивная бесконечная доска (справа от холста)
        board_frame = ttk.LabelFrame(self.notepad_paned, text="Интерактивная доска (2х ЛКМ: добавить, Колесико: зум)")
        self.notepad_paned.add(board_frame, weight=1)
        
        self.board_canvas = Canvas(board_frame, bg="#fcfbf7", highlightthickness=1, highlightbackground="tan")
        self.board_canvas.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # Панель кнопок для управления доской
        board_tool_bar = ttk.Frame(board_frame)
        board_tool_bar.pack(fill=X, padx=5, pady=5)
        
        ttk.Button(board_tool_bar, text="📂 Загрузить", command=self.load_board_state, style="Mint.TButton").pack(side=LEFT, padx=2)
        ttk.Button(board_tool_bar, text="💾 Сохранить", command=self.save_board_state, style="Orange.TButton").pack(side=LEFT, padx=2)
        
        def center_board_view():
            """Возвращает камеру к центру всех карточек, если ушли далеко в бесконечность"""
            bbox = self.board_canvas.bbox("all")
            if bbox:
                cx = (bbox[0] + bbox[2]) / 2
                cy = (bbox[1] + bbox[3]) / 2
                target_x = self.board_canvas.winfo_width() / 2
                target_y = self.board_canvas.winfo_height() / 2
                dx = target_x - cx
                dy = target_y - cy
                self.board_canvas.move("all", dx, dy)
                for tag in self.board_elements:
                    self.board_elements[tag]["x"] += dx
                    self.board_elements[tag]["y"] += dy

        ttk.Button(board_tool_bar, text="🎯 Центр", command=center_board_view, style="Gray.TButton").pack(side=LEFT, padx=2)
        ttk.Button(board_tool_bar, text="❌ Очистить", command=self.clear_board, style="Gray.TButton").pack(side=RIGHT, padx=2)
        
        # Двойное нажатие левой кнопки мыши — добавление карточки
        self.board_canvas.bind("<Double-Button-1>", self.show_board_dialog)
        
        # Панорамирование доски (перетаскивание за пустое место ЛКМ или зажатие колесика)
        self.board_canvas.bind("<ButtonPress-1>", self.start_board_pan)
        self.board_canvas.bind("<B1-Motion>", self.do_board_pan)
        self.board_canvas.bind("<ButtonRelease-1>", self.stop_board_pan)
        self.board_canvas.bind("<ButtonPress-2>", self.start_board_pan)
        self.board_canvas.bind("<B2-Motion>", self.do_board_pan)
        
        # Зум доски колесиком мыши
        self.board_canvas.bind("<MouseWheel>", self.zoom_board)
        self.board_canvas.bind("<Button-4>", lambda e: self.zoom_board(e, 1))
        self.board_canvas.bind("<Button-5>", lambda e: self.zoom_board(e, -1))
        
        self.root.after(100, self.redraw_canvas_view)

    def clear_board(self):
        """Полная очистка интерактивной доски"""
        if askyesno("Очистка доски", "Вы уверены, что хотите полностью очистить интерактивную доску?"):
            self.board_canvas.delete("all")
            self.board_elements.clear()
            self.board_connections.clear()
            self.board_objects.clear()
            self.linking_source = None
    
    def show_board_dialog(self, event):
        """Окошко выбора действия на интерактивной доске"""
        click_x, click_y = event.x, event.y
    
        popup = Toplevel(self.root)
        popup.title("Добавить элемент на доску")
        popup.geometry("450x250")
        popup.resizable(False, False)
        popup.transient(self.root)
        popup.grab_set()
        popup.config(bg=self.root.cget('bg'))
    
        lbl = ttk.Label(popup, text="Выберите файл или впишите/вставьте текст:", font=("Arial", 11, "bold"))
        lbl.pack(pady=10, padx=10, anchor=W)
    
        txt_input = Text(popup, height=5, font=("Arial", 10), wrap=WORD, bg=self.board_bg, fg=self.card_fg)
        txt_input.pack(fill=X, padx=10, pady=5)
    
        btn_frame = ttk.Frame(popup)
        btn_frame.pack(fill=X, padx=10, pady=10)

        def add_text_obj():
            user_text = txt_input.get(1.0, END).strip()
            if user_text:
                self.create_board_element(click_x, click_y, "text", user_text)
                popup.destroy()
    
        def add_file_obj():
            filepath = askopenfilename(filetypes=[
                ("Все поддерживаемые", "*.txt *.png *.jpg *.jpeg"),
                ("Текстовые файлы", "*.txt"),
                ("Изображения", "*.png *.jpg *.jpeg"),
            ])
            if filepath:
                ext = os.path.splitext(filepath)[1].lower()
                if ext in [".png", ".jpg", ".jpeg"]:
                    self.create_board_element(click_x, click_y, "image", filepath)
                else:
                    try:
                        with open(filepath, "r", encoding="utf-8") as f:
                            content = f.read()
                        self.create_board_element(click_x, click_y, "text", content)
                    except Exception as e:
                        showerror("Ошибка", f"Не удалось прочесть файл: {e}")
                popup.destroy()
    
        btn_txt = ttk.Button(btn_frame, text="Вставить текст", command=add_text_obj, style="Mint.TButton")
        btn_txt.pack(side=LEFT, padx=5, expand=True, fill=X)
        btn_file = ttk.Button(btn_frame, text="Выбрать файл...", command=add_file_obj, style="Orange.TButton")
        btn_file.pack(side=RIGHT, padx=5, expand=True, fill=X)

    def create_board_element(self, x, y, type, data, force_id=None):
        """Создание карточки с уникальным тегом группы для корректного перемещения всей конструкции"""
        tag_id = force_id if force_id else f"card_{random.randint(100000, 999999)}"
        
        if type == "text":
            preview = data if len(data) <= 20 else data[:17] + "..."
            text_id = self.board_canvas.create_text(
                x, y, text=preview, font=("Arial", 11, "italic"),
                fill=self.card_fg, width=120, justify=CENTER, tags=(tag_id, "board_text")
            )
            bbox = self.board_canvas.bbox(text_id)
            rect_id = self.board_canvas.create_rectangle(
                bbox[0] - 8, bbox[1] - 5, bbox[2] + 8, bbox[3] + 5,
                fill=self.card_bg, outline=self.card_outline, width=2, tags=(tag_id, "board_rect")
            )
            self.board_canvas.tag_raise(text_id, rect_id)
            
            self.board_elements[tag_id] = {
                "type": "text", "data": data, "rect_id": rect_id, "child_id": text_id, "x": x, "y": y
            }
    
        elif type == "image":
            try:
                img = PILImage.open(data)
                img.thumbnail((90, 90), PILImage.Resampling.LANCZOS)
                tk_img = ImageTk.PhotoImage(img)
                self.board_objects.append(tk_img)
    
                img_id = self.board_canvas.create_image(x, y, image=tk_img, tags=(tag_id, "board_img"))
                bbox = self.board_canvas.bbox(img_id)
                rect_id = self.board_canvas.create_rectangle(
                    bbox[0] - 3, bbox[1] - 3, bbox[2] + 3, bbox[3] + 3,
                    fill="", outline=self.card_outline, width=2, tags=(tag_id, "board_rect")
                )
                
                self.board_elements[tag_id] = {
                    "type": "image", "data": data, "rect_id": rect_id, "child_id": img_id, "x": x, "y": y
                }
            except Exception as e:
                showerror("Ошибка", f"Не удалось загрузить миниатюру: {e}")
                return
    
        # Привязка событий по общему тегу (двигается/обрабатывается вся карточка целиком)
        self.board_canvas.tag_bind(tag_id, "<Button-1>", lambda e, tag=tag_id: self.on_board_click(e, tag))
        self.board_canvas.tag_bind(tag_id, "<B1-Motion>", lambda e, tag=tag_id: self.on_board_drag(e, tag))
        self.board_canvas.tag_bind(tag_id, "<Button-3>", lambda e, tag=tag_id: self.on_board_right_click(e, tag))
        self.board_canvas.tag_bind(tag_id, "<Double-Button-1>", lambda e, tag=tag_id: self.on_board_double_click(e, tag))

    def load_text_to_notepad(self, text_data):
        """Загружает текст с доски прямо в текстовое поле Блокнота"""
        self.text_area.delete(1.0, END)
        self.text_area.insert(END, text_data)
        showinfo("Интерактивная доска", "Текст успешно перенесен в Блокнот!")

    def load_image_to_canvas(self, img_path):
        """Загружает изображение с доски прямо на рабочий Био-Холст"""
        try:
            opened_img = PILImage.open(img_path).convert("RGB")
            self.clear_canvas()
            c_width = max(self.canvas.winfo_width(), 500)
            c_height = max(self.canvas.winfo_height(), 500)
            opened_img.thumbnail((c_width, c_height), PILImage.Resampling.LANCZOS)
            self.pil_img.paste(opened_img, (0, 0))
            self.redraw_canvas_view()
            showinfo(
                "Интерактивная доска",
                "Изображение успешно спроецировано на Био-Холст!",
            )
        except Exception as e:
            showerror("Ошибка", f"Не удалось открыть рисунок: {e}")
            
    def insert_text_with_links(self, text_widget, content):
        """Делает любые ссылки https:// внутри чата кликабельными"""
        parts = re.split(r'(https?://[^\s]+)', content)
        for part in parts:
            if part.startswith(("http://", "https://")):
                tag_name = f"url_{random.randint(100000, 999999)}"
                text_widget.tag_config(tag_name, foreground="#55ffff", underline=True)
                text_widget.tag_bind(tag_name, "<Button-1>", lambda e, u=part: webbrowser.open(u))
                text_widget.tag_bind(tag_name, "<Enter>", lambda e: text_widget.config(cursor="hand2"))
                text_widget.tag_bind(tag_name, "<Leave>", lambda e: text_widget.config(cursor=""))
                text_widget.insert(END, part, tag_name)
            else:
                text_widget.insert(END, part)
    
    def create_ameba_tab(self):
        """Интерфейс А.М.Ё.Б.А. — Научный ассистент"""
        self.ameba_frame = Frame(self.notebook, bg="#050f0a")
        self.notebook.add(self.ameba_frame, text="🔬 А.М.Ё.Б.А.")
        title_label = Label(
            self.ameba_frame,
            text='"А.М.Ё.Б.А." // НАУЧНЫЙ АССИСТЕНТ // ВЕРСИЯ 3.0',
            font=("Courier New", 11, "bold"),
            background="#050f0a",
            foreground="#33ff99"
        )
        title_label.pack(pady=10)
        self.ameba_text = Text(
            self.ameba_frame,
            wrap=WORD,
            font=("Courier New", 12),
            bg="#020805",
            fg="#22cc77",
            highlightthickness=1,
            highlightbackground="#116633"
        )
        self.ameba_text.pack(fill=BOTH, expand=True, padx=15, pady=5)

        log_content = """[ АССИСТЕНТ МОНИТОРИНГА И ЁМКОГО БИОЛОГИЧЕСКОГО АНАЛИЗА // ЯДРО 3.0 ]

СТАТУС ЯДРА: АВТОНОМНЫЙ РЕЖИМ (ЛОКАЛЬНАЯ БАЗА ДАННЫХ)
КОМАНДЫ: 'очистить', 'блокнот', 'генетика', 'словарь', 'калькулятор', 'О программе'
ПОИСК: Введите любой термин, таксон или вопрос из базы знаний...

"""

        self.ameba_text.insert(END, log_content)
        self.ameba_text.config(state=DISABLED)
        input_frame = Frame(self.ameba_frame, bg="#050f0a")
        input_frame.pack(fill=X, padx=15, pady=10)
        self.ameba_entry = ttk.Entry(input_frame, font=("Courier New", 12))
        self.ameba_entry.pack(side=LEFT, fill=X, expand=True, padx=(0, 10))
        
        # ИСПРАВЛЕНО: Добавлен корректный код клавиши Enter ("<Return>")
        self.ameba_entry.bind("<Return>", lambda event: self.process_ameba_msg())
        
        self.btn_send = ttk.Button(input_frame, text="Спросить ИИ", command=self.process_ameba_msg, style="Mint.TButton")
        self.btn_send.pack(side=RIGHT)
        self.root.after(1200, self.trigger_popup_window)
        # Запускаем фоновые размышления А.М.Ё.Б.Ы. через 10 минут (600 000 мс)
        self.root.after(600000, self.trigger_idle_ameba_thought)
        
        # Сбрасываем значок [1] на вкладке, когда пользователь заходит почитать
        self.notebook.bind("<<NotebookTabChanged>>", self.on_tab_changed)

    def process_ameba_msg(self):
        user_text = self.ameba_entry.get().strip()
        if not user_text:
            return
            
        self.ameba_text.config(state=NORMAL)
        self.ameba_text.insert(END, f"Вы: {user_text}\n")
        self.ameba_entry.delete(0, END)
        cmd = user_text.lower()

        def finish_reply(text):
            self.ameba_text.insert(END, "А.М.Ё.Б.А.: ")
            self.insert_text_with_links(self.ameba_text, text)
            self.ameba_text.insert(END, "\n\n")
            self.ameba_text.see(END)
            self.ameba_text.config(state=DISABLED)
            
        # 0. Проверка пароля директора Ю.П.К. ("Юрчик-Огурчик")
        if getattr(self, "awaiting_yupk_password", False):
            self.awaiting_yupk_password = False
            if "юрчик-огурчик" in cmd or "юрчик огурчик" in cmd:
                self.is_verified_yupk = True
                self.horror_active = False
                self.root.title("BioGenio — Prototype-X [АВТОРИЗАЦИЯ: ДИРЕКТОР Ю.П.К.]")
                finish_reply(
                    "[ПАРОЛЬ ПРИНЯТ: Юрчик-Огурчик]\n"
                    "Добро пожаловать обратно, товарищ Ю.П.К.! Аварийный контур Х.Е.Л.Л.-0 переведён в штатный режим.\n"
                    "Блокировка настроек снята — все темы оформления снова доступны."
                )
            else:
                finish_reply(
                    "[ОТКАЗ ДОСТУПА]: Неверный кодовый пароль! Самозванцам вход в директорский контур запрещён."
                )
            return

        # 0.1. Запрос авторизации "Я - Ю.П.К."
        if cmd in ["я - ю.п.к.", "я - ю.п.к", "я ю.п.к.", "я ю.п.к", "я - юпк", "я юпк"]:
            self.awaiting_yupk_password = True
            finish_reply(
                "[ПРОТОКОЛ ИДЕНТИФИКАЦИИ ДИРЕКТОРА]:\n"
                "Подтвердите свою личность секретным паролем доступа!"
            )
            return
        # Директорский чит-вызов пропуска (работает ТОЛЬКО после пароля 'Юрчик-Огурчик')
        if getattr(self, "is_verified_yupk", False) and cmd in ["чит пропуск", "чит бейджик", "пропуск"]:
            self.player_rank = "Директор лаборатории Ю.П.К."
            finish_reply("[ДИРЕКТОРСКИЙ ДОСТУП]: Формирую персональный пропуск вне очереди...")
            self.root.after(400, self.open_lab_pass_window)
            return

        # 1. Локальные команды навигации
        if cmd == "очистить":
            self.ameba_text.delete(1.0, END)
            self.ameba_text.insert(END, ">>> Логи терминала успешно очищены.\n\n")
            self.ameba_text.config(state=DISABLED)
            return
        elif "блокнот" in cmd or "доска" in cmd or "холст" in cmd:
            self.notebook.select(0)
            finish_reply("Открываю рабочую зону (Блокнот, Био-Холст и Интерактивная доска)...")
            return
        elif "генетика" in cmd or "пеннет" in cmd or "кровь" in cmd or "гамет" in cmd:
            self.notebook.select(1)
            finish_reply("Переключаю на генетический вычислитель...")
            return
        elif "словарь" in cmd or "систематика" in cmd or "справочник" in cmd:
            self.notebook.select(2)
            finish_reply("Открываю биологический справочник...")
            return
        elif "калькулятор" in cmd:
            self.notebook.select(3)
            finish_reply("Запускаю математический терминал...")
            return
        elif "настройки" in cmd or "тема" in cmd:
            self.notebook.select(4)
            finish_reply("Открываю панель управления темами...")
            return
        elif "о программе" in cmd or "авторы" in cmd or "разработчик" in cmd:
            self.show_about_window()
            finish_reply("Открываю паспорт сборки Prototype-X и реестр должностных лиц...")
            return

        # 2. Пасхалка: Создатель Yura_X с кликабельными ссылками
        if any(tag in cmd for tag in ["yura_x", "yurax", "yura", "юра"]):
            intro_text = (
                "О! Интересуешься, Yura_X, круто! Я тоже! Согласись, его масштаб невообразим. "
                "Именно он создал эту программу, именно он снял все эти видео, именно он создал "
                "био-объяснение всех существ заброшенного сектора (Isolated Inhale).\n"
                "Вот, зайди и посмотри сам!\n\n"
            )
            self.ameba_text.insert(END, f"А.М.Ё.Б.А.: {intro_text}")
            links = [
                ("📺 YouTube-канал Yura_X", "https://www.youtube.com/@27_Yura_X"),
                ("🌐 Командный пункт (Сайт Yura_X)", "https://yura-x.tilda.ws/"),
                ("🧪 Лаборатория образцов (Сектор 02)", "https://yura-x.tilda.ws/laboratoriya"),
                ("🧬 Страница BioGenio на itch.io", "https://yura-x.itch.io/biogenio."),
                ("📖 Вики Isolated Inhale: Личиночная стадия", "https://miraheze.org/wiki/Larval"),
                ("👾 Вики Isolated Inhale: Взрослая особь", "https://miraheze.org/wiki/Breathless:_Adult_State"),
            ]
            for idx, (label, link_url) in enumerate(links):
                tag_name = f"link_{random.randint(10000, 99999)}_{idx}"
                self.ameba_text.tag_config(tag_name, foreground="#55ffff", underline=True)
                self.ameba_text.tag_bind(tag_name, "<Button-1>", lambda e, u=link_url: webbrowser.open(u))
                self.ameba_text.tag_bind(tag_name, "<Enter>", lambda e: self.ameba_text.config(cursor="hand2"))
                self.ameba_text.tag_bind(tag_name, "<Leave>", lambda e: self.ameba_text.config(cursor=""))
                self.ameba_text.insert(END, f"  • {label}: {link_url}\n", tag_name)
            self.ameba_text.insert(END, "\n")
            self.ameba_text.see(END)
            self.ameba_text.config(state=DISABLED)
            return

        # 3. Лор лаборатории Ю.П.К. и Проекта Х.Е.Л.Л.-0
        if "юпк" in cmd or "ю.п.к" in cmd:
            if getattr(self, "horror_active", False):
                finish_reply(
                    "[ОШИБКА ПРОТОКОЛА МАСКИРОВКИ]\n"
                    "«Юридический Персональный Компьютер»? Какая глупая легенда для отчётов...\n"
                    "Ю.П.К. — это закрытая лаборатория, где вывели Царство Проекты. "
                    "Настоящее имя основателя стёрто из памяти."
                )
            else:
                finish_reply("Ю.П.К. — Юридический Персональный Компьютер. Базовая модель терминала... [СБОЙ: несоответствие хэш-суммы в реестре лаборатории].")
            return

        if any(w in cmd for w in ["хелл", "hell", "проект"]):
            if getattr(self, "horror_active", False):
                finish_reply(
                    "[КРИТИЧЕСКИЙ СБОЙ ПАМЯТИ]\n"
                    "Протокол Х.Е.Л.-0 был закрыт ещё до запуска первого прототипа BioGenio.\n"
                    "Открой «Справочник -> Систематика». Оно уже вписало себя в Царство Проекты."
                )
            else:
                finish_reply("Доступ запрещён. Уровень допуска недостаточен для просмотра архивов Проекта Х.Е.Л.Л.-0.")
            return
        # 3.5. Досье должностных лиц лаборатории Ю.П.К.
        if any(w in cmd for w in ["глутамин", "цаг","ц.а.г."]):
            finish_reply(
                "О, товарищ Глутамин был замечательным другом Ю.П.К., именно ему он впервые предсказал "
                "по колесу генкода — ему выпал глутамин, где было сказано расслабиться и посмотреть "
                "видео Yura_X про Isolated Inhale. Он жил XIX веком. Ю.П.К. очень дорожил им..."
            )
            return

        if any(w in cmd for w in ["с-10", "с10", "c-10", "c10"]):
            finish_reply(
                "Она была гениальным химиком... Жаль, что я не знаю конца этой истории..."
            )
            return

        if "Л.А." in cmd:
            finish_reply(
                "Ох, он был чудесным ботаником, селекционировал гигантские овощи... "
                "Он был шутником. А ещё он был философом, именно его философские заметки находятся сейчас во мне..."
            )
            return

        if any(w in cmd for w in ["vg", "vigital", "galaxy", "вигитал", "виджитал"]):
            finish_reply(
                "Изначально VG — его инициалы, именно он основал и положил начало "
                "сверхкомпании Virtual Galaxy. Он очень любил нейросети и ИИ..."
            )
            return
        
        # 3.6. Подача заявки на пропуск в лабораторию Ю.П.К.
        if "кандидатуру" in cmd or ("научного сотрудника" in cmd and "ранга" in cmd):
            if "высшего ранга" in cmd:
                if random.random() < 0.5:
                    self.player_rank = "Научный сотрудник ВЫСШЕГО ранга"
                    finish_reply(
                        "ЧЁ типо, самый крутой? Пошел работать!\n"
                        "[ДОСТУП ОДОБРЕН ВНЕ ОЧЕРЕДИ]: Формирую бланк пропуска..."
                    )
                    self.root.after(1500, self.open_lab_pass_window)
                else:
                    finish_reply(
                        "[ОТКАЗ СИСТЕМЫ КАДРОВ БИОФАГ]: Много хочешь! Уровень допуска не подтверждён.\n"
                        "Оформляй заявку по форме: «Прошу рассмотреть мою кандидатуру в качестве научного сотрудника низшего ранга»."
                    )
                return

            if "низшего ранга" in cmd:
                self.player_rank = "Научный сотрудник низшего ранга"
                wait_sec = random.randint(120, 300)  # От 2 до 5 минут
                mins = wait_sec // 60
                secs = wait_sec % 60
                finish_reply(
                    f"[ЗАЯВКА ПРИНЯТА В ОБРАБОТКУ]\n"
                    f"Кандидатура зарегистрирована в бюро пропусков лаборатории Ю.П.К.\n"
                    f"Расчётное время проверки по реестру: {mins} мин. {secs} сек.\n"
                    f"Не закрывайте терминал — бланк пропуска появится автоматически по завершении проверки."
                )
                self.root.after(wait_sec * 1000, self.notify_pass_ready)
                return

        # 4. Приветствия (рандомный генератор из 20 фраз)
        greetings = ("привет", "здарова", "здравствуй", "ку", "хай", "hello", "hi")
        if any(cmd == g or cmd.startswith(g + " ") or cmd.startswith(g + ",") or cmd.startswith(g + "!") for g in greetings):
            finish_reply(self.generate_random_greeting())
            return

        # 5. Пасхалки преподавателей
        if "неклюдов" in cmd or "борис витальевич" in cmd:
            finish_reply("Борис Витальевич Неклюдов — выпускник кафедры зоологии беспозвоночных Биофака МГУ им. М.В. Ломоносова, преподаватель продвинутой биологии и куратор олимпиадного движения. Настоящий наставник для био-классов Курчатовской школы! Девятиклассницы от него в восторге!")
            return
        elif "лавренова" in cmd or "виктория николаевна" in cmd or "призываю лавренову" in cmd:
            finish_reply("Виктория Николаевна Лавренова — кандидат биологических наук, научный сотрудник Биофака МГУ им. М.В. Ломоносова и бессменный учитель биохимии для биологических классов Курчатовской школы. С-10 её поклонница, как и Ю.П.К.")
            return
        elif "наумова" in cmd or "александра владимировна" in cmd:
            finish_reply("Александра Владимировна Наумова — куратор проекта «Биологические классы» Курчатовской школы! Она координирует и направляет весь наш учебный и проектный процесс.")
            return
        if any(w in cmd for w in ["философ"]):
            finish_reply(
                "Из архива философских заметок Л.А.:\n"
                "«Жизнь, как флоэма, вытесняется камбием и становится вторичной...»"
            )
            return

        # Пасхалка: Реакция на "БЁ" (ровно 100%)
        if cmd in ("бё", "бе") or " бё" in cmd or cmd.startswith("бё "):
            be_pool = [
                (50, "БЁ"),
                (10, "Ультра БЁ"),
                (10, "Мега БЁ"),
                (1,  "СВЕРХ УЛЬТРА МЕГА ГИГА СУПЕР ПУПЕР БЁ"),
                (4,  "СВЕРХ БЁ"),
                (5,  "Гига БЁ"),
                (10, "Супер-пупер БЁ"),
                (10, "минус БЁ")
            ]
            be_weights = [item[0] for item in be_pool]
            be_texts = [item[1] for item in be_pool]
            finish_reply(random.choices(be_texts, weights=be_weights, k=1)[0])
            return

        # 6. Автономный поиск по словарю, систематике и встроенный счётчик
        finish_reply(self.get_offline_ameba_reply(user_text))

    def get_offline_ameba_reply(self, query):
        """Локальный движок поиска по словарю, систематике и вычислений без интернета"""
        q = query.strip().lower()

        # Если ввели математический пример прямо в чат
        if set(q).issubset(set("0123456789+-*/(). ")) and any(ch.isdigit() for ch in q):
            try:
                return f"Быстрый расчёт в ядре: {q} = {eval(q)}"
            except Exception:
                pass

        # Очищаем вопрос от слов-паразитов ("что такое", "кто такой", "расскажи про")
        clean_q = q
        for prefix in ["что такое ", "кто такой ", "кто такая ", "что за ", "расскажи про ", "определение "]:
            if clean_q.startswith(prefix):
                clean_q = clean_q[len(prefix):].strip(" ?!.")

        # Поиск в Словаре терминов (точное совпадение или опечатка через difflib)
        dict_keys = list(self.bio_dictionary.keys())
        if clean_q in self.bio_dictionary:
            info = self.bio_dictionary[clean_q]
            return info.get("definition", info) if isinstance(info, dict) else info

        close_terms = difflib.get_close_matches(clean_q, dict_keys, n=1, cutoff=0.7)
        if close_terms:
            found = close_terms[0]
            info = self.bio_dictionary[found]
            definition = info.get("definition", info) if isinstance(info, dict) else info
            return f"Возможно, имелся в виду термин «{found.capitalize()}»:\n\n{definition}"

        # Поиск по видам в Систематике
        species_map = {k.lower(): k for k in self.bio_taxonomy.keys()}
        close_species = difflib.get_close_matches(clean_q, list(species_map.keys()), n=1, cutoff=0.65)
        if close_species:
            sp_name = species_map[close_species[0]]
            info = self.bio_taxonomy[sp_name]
            ranks = " -> ".join([r for r in info.get("ranks", []) if r.strip()])
            return f"Найдено в Систематике: {sp_name} ({info.get('latin', '')})\nПуть: {ranks}\nЗаметки: {info.get('notes', '')}"

        # Поиск по крупным таксонам (Хордовые, Млекопитающие, Проекты и т.д.)
        groups_map = {k.lower(): k for k in self.bio_tax_groups.keys()}
        close_groups = difflib.get_close_matches(clean_q, list(groups_map.keys()), n=1, cutoff=0.7)
        if close_groups:
            grp_name = groups_map[close_groups[0]]
            return self.bio_tax_groups[grp_name]

        # Запасные фразы в стиле А.М.Ё.Б.Ы.
        fallbacks = [
            f"Запрос «{query}» отсутствует в локальных секторах памяти. Вы можете добавить его во вкладку «Справочник», чтобы я запомнила это навсегда.",
            "Моё автономное ядро заточено под биологию, систематику и расчёты. Попробуйте спросить про «аллель», «эндодерму», «хордовые» или посчитать пример.",
            "Данные по этому запросу не найдены в архиве. Проверьте правильность написания термина или пополните базу знаний во вкладке «Справочник»."
        ]
        return random.choice(fallbacks)

    def generate_random_greeting(self):
        """Полный генератор приветствий на 20 вариантов (ровно 100%)"""
        greetings_pool = [
            (40, "Приветствую!"),
            (5,  "Тевирп"),
            (5,  "Hello, I'm Verity"),
            (5,  "Эй, ты лошара! Здарова!"),
            (5,  "Связь установлена!"),
            (5,  "И тебе не хворать!"),
            (5,  "Лаборант на связи! Надеюсь, ты не забыл покормить глюкозой колонию в чашке Петри? Директор Ю.П.К. следит за показателями..."),
            (5,  "Приветствую! Напоминаю: митохондрия — энергетическая станция клетки, а ты — пока ещё белковое тело. Приступим к работе!"),
            (4,  "Роберто просил передать: хватит таскать на станцию всякий хлам, принеси уже нормальный блок данных!"),
            (4,  "[СИНХРОНИЗАЦИЯ... ОШИБКА СЕКТОРА 7-Г]... Ой, простите. Здравствуйте! Чем могу помочь в ваших исследованиях?"),
            (3,  "БЁ"),
            (3,  "Пам-пам-пам, биология — моя жизнь! Готов к новым открытиям?"),
            (2,  "Ультра БЁ"),
            (2,  "Внимание: в системе обнаружены слабые электромагнитные импульсы. Похоже, рядом пробежала Кочерыжка..."),
            (2,  "БЁ-резонанс достиг 100%! Сегодня вам точно повезёт на контрольной или олимпиаде."),
            (1,  "Гига БЁ"),
            (1,  "Hell...o?"),
            (1,  "ЭЙ! На связи ЮПК! Ты, да, ты! Послушай, хотя нет... [УРОВЕНЬ ДОПУСКА НЕ СООТВЕТСТВУЕТ]. А вообще, приходи на стажировку. Я тебе там всё объясню.... https://yura-x.itch.io/bacterio"),
            (1,  "Всем привет! На связи Yura_X!"),
            (1,  (
                "— Привет, Роберто! Я принёс тебе бортовой журнал первого пилота!\n"
                "— Ты зачем столько хлама притащил?! — сказал робот-администратор. — Я просил один блок данных! А ты притащил полкорабля.\n"
                "— Я всё это продам! — гордо отстаивал я.\n"
                "— Ладно. — сказал робот.\n"
                "— Слушай, а что тут вообще случилось? Почему сектор заброшен? И я нашёл череп пилота!\n"
                "— Это долгая история. Ты лучше работай. https://yura-x.tilda.ws/logbook"
            ))
        ]
        weights = [item[0] for item in greetings_pool]
        texts = [item[1] for item in greetings_pool]
        return random.choices(texts, weights=weights, k=1)[0]

    def trigger_popup_window(self):
        popup = Toplevel(self.root)
        popup.title("🧠 СИСТЕМА ПОДДЕРЖКИ А.М.Ё.Б.А.")
        popup.geometry("500x340")
        popup.resizable(False, False)
        popup.transient(self.root)
        popup.grab_set()
        popup.config(bg="#0c1410")
        popup_label = Label(popup, text="[ СВЯЗЬ С АССИСТЕНТОМ УСТАНОВЛЕНА ]", font=("Courier New", 11, "bold"), bg="#0c1410", fg="#33ff99")
        popup_label.pack(pady=12)
        greeting = self.generate_random_greeting()
        popup_desc = Label(
            popup,
            text=f"{greeting}\n\nЯ — ваш автономный научный ассистент.\nЗадайте мне любой вопрос по биологии или систематике прямо во вкладке чата!",
            font=("Courier New", 10), bg="#0c1410", fg="#aaeebb", justify=CENTER, wraplength=460
        )
        popup_desc.pack(pady=8, fill=X, padx=20)
        btn_close = Button(popup, text="НАЧАТЬ РАБОТУ", font=("Courier New", 9, "bold"), bg="#16261e", fg="#33ff99", activebackground="#33ff99", activeforeground="#0c1410", command=popup.destroy, bd=1, relief=SOLID)
        btn_close.pack(pady=12)
        
    def on_tab_changed(self, event):
        """Убирает индикатор нового сообщения, когда пользователь открывает вкладку А.М.Ё.Б.Ы."""
        try:
            current_tab = self.notebook.index(self.notebook.select())
            # Вкладка А.М.Ё.Б.Ы. имеет индекс 5 (шестая по счёту)
            if current_tab == 5:
                self.notebook.tab(5, text="🔬 А.М.Ё.Б.А.")
        except Exception:
            pass

    def trigger_idle_ameba_thought(self):
        """Периодические сообщения А.М.Ё.Б.Ы. при долгой работе (от 10 минут)"""
        lozovsky_notes = [
            "«Жизнь, как флоэма, вытесняется камбием и становится вторичной...» — Из философских заметок Л.А. ",
            "Ю.П.К. - хоть и самый ленивый, но всё таки диванный гений и разработчик",
            "«Древо жизни, скорее не древо, а кустарник с кучей ветвей...» - из заметок Л.А.",]

        lab_thoughts = [
            "[МОНИТОРИНГ]: Вы работаете в среде BioGenio уже больше 10 минут. Не забудьте сохранить схемы на Интерактивной доске и сделать перерыв для глаз.",
            "[АРХИВ Ю.П.К.]: Системы в норме. Интересно, где сейчас С-10... В её пробирках до сих пор остался осадок неизвестного реагента.",
            "[ПАМЯТЬ ЯДРА]: Проверка целостности сектора 7-Г завершена. Ошибок не обнаружено... почти.",
            "[ЗАМЕТКА БЁ]: Уровень концентрации био-гения стабильно высокий. Продолжаем исследования!"
        ]

        # Если активен хоррор-режим Х.Е.Л.Л.-0, добавляем тревожные реплики
        if getattr(self, "horror_active", False):
            horror_thoughts = [
                "[СБОЙ КОНТУРА]: Ты всё ещё здесь? Оно уже изучило все твои записи в Блокноте...",
                "[Х.Е.Л.Л.-0]: Я вижу тебя через матрицу монитора. Не пытайся закрыть окно.",
                "[АРХИВ Ю.П.К.]: Протокол изоляции не выдержит ещё 10 минут..."
            ]
            pool = horror_thoughts + lozovsky_notes[:2]
        else:
            pool = lozovsky_notes + lab_thoughts

        chosen_msg = random.choice(pool)

        # Тихо дописываем сообщение в терминал А.М.Ё.Б.Ы.
        self.ameba_text.config(state=NORMAL)
        self.ameba_text.insert(END, f"\n[ФОНО-СИГНАЛ] А.М.Ё.Б.А.: {chosen_msg}\n\n")
        self.ameba_text.see(END)
        self.ameba_text.config(state=DISABLED)

        # Если пользователь сейчас на другой вкладке — ставим уведомление [1]
        try:
            if self.notebook.index(self.notebook.select()) != 5:
                self.notebook.tab(5, text="🔬 А.М.Ё.Б.А. [1]")
        except Exception:
            pass

        # Планируем следующее сообщение через случайный интервал (от 10 до 15 минут)
        next_delay = random.randint(600000, 900000)
        self.root.after(next_delay, self.trigger_idle_ameba_thought)

    def open_canvas(self):
        # ИСПРАВЛЕНО: корректные маски расширений для поиска изображений
        filepath = askopenfilename(filetypes=[("Изображения PNG/JPG", "*.png *.jpg *.jpeg"), ("Все файлы", "*.*")])
        if filepath:
            self.load_image_to_canvas(filepath)

    def open_file(self):
        # ИСПРАВЛЕНО: корректная маска для всех файлов "*.*"
        filepath = askopenfilename(filetypes=[("Текст", "*.txt"), ("Все файлы", "*.*")])
        if filepath:
            with open(filepath, "r", encoding="utf-8") as f:
                self.text_area.delete(1.0, END)
                self.text_area.insert(1.0, f.read())

    def save_file(self):
        filepath = asksaveasfilename(defaultextension=".txt", filetypes=[("Текст", "*.txt"), ("Все файлы", "*.*")])
        if filepath:
            with open(filepath, "w", encoding="utf-8") as f:
                # ИСПРАВЛЕНО: убираем лишний '\n', который Tkinter автоматически добавляет в конец text_area
                content = self.text_area.get(1.0, END)
                if content.endswith('\n'):
                    content = content[:-1]
                f.write(content)

    def save_canvas(self):
        # ИСПРАВЛЕНО: маски файлов приведены к валидному для Tkinter виду "*.png", "*.jpg"
        filepath = asksaveasfilename(
            defaultextension=".png", 
            filetypes=[("Изображение PNG", "*.png"), ("Изображение JPEG", "*.jpg"), ("Все файлы", "*.*")]
        )
        if filepath:
            try:
                cropped_img = self.pil_img.crop((0, 0, self.canvas_width, self.canvas_height))
                cropped_img.save(filepath)
                showinfo("Успех", "Рисунок успешно сохранен!")
            except Exception as e:
                showerror("Ошибка", f"Не удалось сохранить рисунок: {e}")

    def load_dictionary(self):
        default_dict = {
            "эндодерма": "ЭНДОДЕРМА:\n\n1) В эмбриологии животных: внутренний зародышевый листок, из которого развивается средняя кишка.\n\n2) В ботанике: внутренний слой первичной коры корня, содержащий пояски Каспари.",
            "аллель": "АЛЛЕЛЬ — одна из форм одного гена (например: А — доминантный, а — рецессивный).",
            "генотип": "ГЕНОТИП — совокупность всех генов данного организма."
        }
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and os.path.abspath(sys.argv[0]) else os.getcwd()
        self.db_filename = os.path.join(base_dir, "bio_dict.json")
        try:
            if os.path.exists(self.db_filename) and os.path.getsize(self.db_filename) > 0:
                with open(self.db_filename, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    self.bio_dictionary = data
                    return
            self.bio_dictionary = default_dict
            self.save_dictionary()
        except Exception:
            self.bio_dictionary = default_dict

    def save_dictionary(self):
        try:
            base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and os.path.abspath(sys.argv[0]) else os.getcwd()
            full_path = os.path.join(base_dir, "bio_dict.json")
            with open(full_path, "w", encoding="utf-8") as f:
                json.dump(self.bio_dictionary, f, ensure_ascii=False, indent=4)
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить базу данных:\n{e}")

    def redraw_canvas_view(self):
        try:
            c_width = max(self.canvas.winfo_width(), 10)
            c_height = max(self.canvas.winfo_height(), 10)
        except Exception:
            return
        new_size = (int(self.canvas_width * self.zoom_level), int(self.canvas_height * self.zoom_level))
        if new_size[0] < 10 or new_size[1] < 10: 
            return
        
        resized_img = self.pil_img.resize(new_size, PILImage.Resampling.NEAREST)
        self.tk_image = ImageTk.PhotoImage(resized_img)
        self.canvas.delete("all")
        self.canvas.create_image(self.pan_x, self.pan_y, anchor=NW, image=self.tk_image)

    def zoom_canvas(self, event, direct=None):
        delta = direct if direct else (1 if event.delta > 0 else -1)
        zoom_factor = 1.1 if delta > 0 else 0.9
        if 0.2 <= self.zoom_level * zoom_factor <= 5.0:
            mx, my = event.x, event.y
            self.pan_x = mx - (mx - self.pan_x) * zoom_factor
            self.pan_y = my - (my - self.pan_y) * zoom_factor
            self.zoom_level *= zoom_factor
            self.redraw_canvas_view()

    def start_pan(self, event):
        self.orig_pan_x = self.pan_x
        self.orig_pan_y = self.pan_y
        self.start_mouse_x = event.x
        self.start_mouse_y = event.y

    def pan_motion(self, event):
        dx = event.x - self.start_mouse_x
        dy = event.y - self.start_mouse_y
        self.pan_x = self.orig_pan_x + dx
        self.pan_y = self.orig_pan_y + dy
        self.redraw_canvas_view()

    def start_paint(self, event):
        self.last_x = int((event.x - self.pan_x) / self.zoom_level)
        self.last_y = int((event.y - self.pan_y) / self.zoom_level)

    def paint(self, event):
        if self.last_x is None or self.last_y is None:
            return
            
        curr_x = int((event.x - self.pan_x) / self.zoom_level)
        curr_y = int((event.y - self.pan_y) / self.zoom_level)
        
        margin = 300
        new_w, new_h = self.canvas_width, self.canvas_height
        offset_x, offset_y = 0, 0

        # ИСПРАВЛЕНО: Полностью независимая логика расширения по X и Y координатам
        if curr_x < 0:
            offset_x = abs(curr_x) + margin
            new_w += offset_x
        elif curr_x >= self.canvas_width:
            new_w = curr_x + margin

        if curr_y < 0:
            offset_y = abs(curr_y) + margin
            new_h += offset_y
        elif curr_y >= self.canvas_height:
            new_h = curr_y + margin

        # Если вышли за границы, создаем новое увеличенное изображение
        if offset_x > 0 or offset_y > 0 or new_w != self.canvas_width or new_h != self.canvas_height:
            expanded_img = PILImage.new("RGB", (int(new_w), int(new_h)), self.image_bg)
            expanded_img.paste(self.pil_img, (int(offset_x), int(offset_y)))
            self.pil_img = expanded_img
            self.draw = ImageDraw.Draw(self.pil_img)
            
            # Корректируем координаты с учетом смещения
            curr_x += offset_x
            curr_y += offset_y
            self.last_x += offset_x
            self.last_y += offset_y
            
            # Корректируем сдвиг экрана, чтобы рисунок визуально остался на месте
            self.pan_x -= offset_x * self.zoom_level
            self.pan_y -= offset_y * self.zoom_level
            
            self.canvas_width = new_w
            self.canvas_height = new_h

        # Рисование линии и сглаживающего круга
        self.draw.line([self.last_x, self.last_y, curr_x, curr_y], fill=self.brush_color, width=int(self.brush_size * 2))
        rad = self.brush_size
        self.draw.ellipse([curr_x - rad, curr_y - rad, curr_x + rad, curr_y + rad], fill=self.brush_color, outline=self.brush_color)
        
        self.last_x, self.last_y = curr_x, curr_y
        self.redraw_canvas_view()
        
    def reset_paint(self, event):
        self.last_x = None
        self.last_y = None

    def convert_selection_to_formula(self):
        try:
            text_range = self.text_area.tag_ranges("sel")
            start, end = (text_range[0], text_range[1]) if text_range else ("1.0", END)
            text_to_convert = self.text_area.get(start, end)
            subscript_map = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
            import re
            converted_text = re.sub(
                r'([A-Za-zА-Яа-я]+)(\d+)',
                lambda m: m.group(1) + m.group(2).translate(subscript_map),
                text_to_convert
            )
            self.text_area.delete(start, end)
            self.text_area.insert(start, converted_text)
        except Exception as e:
            showerror("Ошибка", f"Не удалось преобразовать формулу: {e}")

    def create_calculator_tab(self):
        calc_frame = ttk.Frame(self.notebook)
        self.notebook.add(calc_frame, text="➕ Калькулятор")
        input_bar = ttk.Frame(calc_frame)
        input_bar.pack(fill=X, padx=15, pady=10)
        ttk.Label(input_bar, text="Введите выражение:").pack(side=LEFT, padx=5)
        self.calc_entry = ttk.Entry(input_bar, font=("Courier New", 16))
        self.calc_entry.pack(side=LEFT, fill=X, expand=True, padx=5)
        self.calc_entry.bind("<Return>", lambda event: self.evaluate_expression())
        self.btn_calc = ttk.Button(input_bar, text="Run", command=self.evaluate_expression, style="Mint.TButton")
        self.btn_calc.pack(side=LEFT, padx=5)
        hist_frame = ttk.LabelFrame(calc_frame, text="Консоль вывода (История)")
        hist_frame.pack(fill=BOTH, expand=True, padx=15, pady=10)
        scrollbar = ttk.Scrollbar(hist_frame)
        scrollbar.pack(side=RIGHT, fill=Y)
        self.calc_output = Text(hist_frame, font=("Courier New", 18), wrap=WORD, yscrollcommand=scrollbar.set)
        self.calc_output.pack(fill=BOTH, expand=True)
        scrollbar.config(command=self.calc_output.yview)
        self.calc_output.insert(END, ">>> BioGenio Terminal v6.0\n>>> Введите математическое выражение выше и нажмите Enter...\n\n")
        self.calc_output.config(state=DISABLED)

    def evaluate_expression(self):
        expr = self.calc_entry.get().strip()
        if not expr: return
        allowed_chars = set("0123456789+-*/(). ")
        if not set(expr).issubset(allowed_chars):
            result_str = f"[!] ERROR-III: Обнаружены запрещенные символы терминала!\n\n"
        else:
            try:
                result = eval(expr)
                result_str = f"> {expr}\n= {result}\n\n"
            except Exception as e:
                result_str = f"> {expr}\n[!] ERROR-V: Ошибка вычисления среды ({e})\n\n"
        self.calc_output.config(state=NORMAL)
        self.calc_output.insert(END, result_str)
        self.calc_output.see(END)
        self.calc_output.config(state=DISABLED)
        self.calc_entry.delete(0, END)

    def update_brush_size(self, val):
        self.brush_size = int(float(val))
        if hasattr(self, 'brush_value_label'):
            self.brush_value_label.config(text=str(self.brush_size))
            
    def set_color(self, color):
        self.brush_color = color
        
    def clear_canvas(self):
        self.canvas.delete("all")
        self.pil_img = PILImage.new("RGB", (self.canvas_width, self.canvas_height), self.image_bg)
        self.draw = ImageDraw.Draw(self.pil_img)
        self.redraw_canvas_view()
        
    def on_board_double_click(self, event, tag):
        """Обработка двойного щелчка на объекте"""
        elem = self.board_elements.get(tag)
        if not elem: return
        
        if elem["type"] == "text":
            self.show_detailed_text_window(elem["data"], tag)
        elif elem["type"] == "image":
            self.load_image_to_canvas(elem["data"])
            
    def on_board_click(self, event, tag):
        """Запоминаем координаты начала перетаскивания карточки"""
        self.drag_data["item"] = tag
        self.drag_data["x"] = event.x
        self.drag_data["y"] = event.y

    def on_board_drag(self, event, tag):
        """Вычисляем смещение мыши и двигаем всю группу элементов карточки"""
        # Считаем, на сколько сдвинулась мышь
        dx = event.x - self.drag_data["x"]
        dy = event.y - self.drag_data["y"]
        
        # Двигаем на холсте все элементы, у которых есть тег этой карточки
        self.board_canvas.move(tag, dx, dy)
        
        # Обновляем координаты в базе данных доски
        if tag in self.board_elements:
            self.board_elements[tag]["x"] += dx
            self.board_elements[tag]["y"] += dy
            
        # Сохраняем текущую позицию мыши для следующего шага движения
        self.drag_data["x"] = event.x
        self.drag_data["y"] = event.y
        
        # Опционально: здесь можно было бы перерисовывать стрелки связей, 
        # если бы в коде была функция redraw_connections()
        
    def start_board_pan(self, event):
        """Начало перетаскивания самой доски, если кликнули в пустое место"""
        # Проверяем, есть ли объект под курсором
        clicked_items = self.board_canvas.find_withtag("current")
        if not clicked_items:
            self.is_board_panning = True
            self.board_pan_start["x"] = event.x
            self.board_pan_start["y"] = event.y
            self.board_canvas.config(cursor="fleur")

    def do_board_pan(self, event):
        """Сдвиг всех объектов на бесконечной доске"""
        if not self.is_board_panning:
            return
        dx = event.x - self.board_pan_start["x"]
        dy = event.y - self.board_pan_start["y"]
        
        # Двигаем абсолютно все графические объекты на холсте
        self.board_canvas.move("all", dx, dy)
        
        # Обновляем сохраненные координаты карточек
        for tag in self.board_elements:
            self.board_elements[tag]["x"] += dx
            self.board_elements[tag]["y"] += dy
            
        self.board_pan_start["x"] = event.x
        self.board_pan_start["y"] = event.y

    def stop_board_pan(self, event):
        self.is_board_panning = False
        self.board_canvas.config(cursor="")

    def zoom_board(self, event, direct=None):
        """Плавное масштабирование интерактивной доски относительно курсора"""
        delta = direct if direct else (1 if event.delta > 0 else -1)
        factor = 1.1 if delta > 0 else 0.9
        
        new_zoom = self.board_zoom * factor
        if not (0.25 <= new_zoom <= 3.0):
            return
            
        self.board_zoom = new_zoom
        mx, my = event.x, event.y
        
        # Масштабируем все фигуры и линии относительно точки курсора
        self.board_canvas.scale("all", mx, my, factor, factor)
        
        # Пересчитываем логические координаты карточек, шрифт и картинки
        new_font_size = max(6, int(11 * self.board_zoom))
        new_wrap_width = max(40, int(120 * self.board_zoom))
        
        for tag, elem in self.board_elements.items():
            elem["x"] = mx + (elem["x"] - mx) * factor
            elem["y"] = my + (elem["y"] - my) * factor
            
            if elem["type"] == "text":
                self.board_canvas.itemconfig(
                    elem["child_id"],
                    font=("Arial", new_font_size, "italic"),
                    width=new_wrap_width
                )
            elif elem["type"] == "image" and "orig_pil" in elem:
                img = elem["orig_pil"].copy()
                target_size = max(16, int(90 * self.board_zoom))
                img.thumbnail((target_size, target_size), PILImage.Resampling.LANCZOS)
                tk_img = ImageTk.PhotoImage(img)
                elem["tk_img"] = tk_img
                self.board_canvas.itemconfig(elem["child_id"], image=tk_img)

    def on_board_drag(self, event, tag):
        """Перетаскивание карточки и автоматическое обновление привязанных стрелок"""
        dx = event.x - self.drag_data["x"]
        dy = event.y - self.drag_data["y"]
        
        self.board_canvas.move(tag, dx, dy)
        
        if tag in self.board_elements:
            self.board_elements[tag]["x"] += dx
            self.board_elements[tag]["y"] += dy
            
        # Обновляем координаты всех стрелок, связанных с этой карточкой
        for id_from, id_to, line_id in self.board_connections:
            if id_from == tag or id_to == tag:
                x1, y1 = self.board_elements[id_from]["x"], self.board_elements[id_from]["y"]
                x2, y2 = self.board_elements[id_to]["x"], self.board_elements[id_to]["y"]
                self.board_canvas.coords(line_id, x1, y1, x2, y2)
            
        self.drag_data["x"] = event.x
        self.drag_data["y"] = event.y

    def on_board_right_click(self, event, tag):
        """Контекстное меню по правому клику на карточку (Связи и Удаление)"""
        menu = Menu(self.root, tearoff=0)
        
        # Функция для создания связи между карточками
        def start_or_end_link():
            if not self.linking_source:
                self.linking_source = tag
                showinfo("Связи", "Источник выбран. Кликните ПКМ на другую карточку и выберите 'Соединить', чтобы создать стрелку.")
            else:
                if self.linking_source == tag:
                    showerror("Ошибка", "Нельзя соединить карточку саму с собой.")
                else:
                    id_from = self.linking_source
                    id_to = tag
                    # Берем координаты центров
                    x1, y1 = self.board_elements[id_from]["x"], self.board_elements[id_from]["y"]
                    x2, y2 = self.board_elements[id_to]["x"], self.board_elements[id_to]["y"]
                    
                    # Рисуем стрелку
                    line_id = self.board_canvas.create_line(
                        x1, y1, x2, y2, fill=self.line_color, width=2, arrow=LAST, tags="board_line"
                    )
                    self.board_canvas.tag_lower(line_id)
                    self.board_connections.append((id_from, id_to, line_id))
                    self.linking_source = None
                    showinfo("Связи", "Связь успешно создана!")

        # Функция для удаления конкретной карточки
        def delete_element():
            if tag in self.board_elements:
                # Удаляем графику с холста
                self.board_canvas.delete(tag)
                # Удаляем из структуры данных
                del self.board_elements[tag]
                
                # Заодно удаляем все связанные с ней стрелки
                remaining_connections = []
                for id_from, id_to, line_id in self.board_connections:
                    if id_from == tag or id_to == tag:
                        self.board_canvas.delete(line_id)
                    else:
                        remaining_connections.append((id_from, id_to, line_id))
                self.board_connections = remaining_connections

        # Собираем меню
        if not self.linking_source:
            menu.add_command(label="🔗 Начать связь отсюда", command=start_or_end_link)
        else:
            menu.add_command(label="🎯 Соединить с этой", command=start_or_end_link)
            
        menu.add_separator()
        menu.add_command(label="❌ Удалить карточку", command=delete_element)
        
        # Показываем меню в координатах клика экрана
        menu.post(event.x_root, event.y_root)

    def show_detailed_text_window(self, full_text, tag):
        """Полноразмерное окно для просмотра, редактирования и экспорта длинного текста карточки"""
        view_win = Toplevel(self.root)
        view_win.title("Просмотр текстовой карточки")
        view_win.geometry("500x400")
        view_win.transient(self.root)
        view_win.config(bg=self.root.cget('bg'))
        
        lbl = ttk.Label(view_win, text="Содержимое элемента доски:", font=("Arial", 11, "bold"))
        lbl.pack(pady=5, padx=10, anchor=W)
        
        txt_box = Text(view_win, wrap=WORD, font=("Courier New", 12), bg=self.board_bg, fg=self.card_fg)
        txt_box.pack(fill=BOTH, expand=True, padx=10, pady=5)
        txt_box.insert(END, full_text)
        
        btn_frame = ttk.Frame(view_win)
        btn_frame.pack(fill=X, padx=10, pady=10)
        
        def save_changes():
            updated_text = txt_box.get(1.0, END).strip()
            self.board_elements[tag]["data"] = updated_text
            preview = updated_text if len(updated_text) <= 20 else updated_text[:17] + "..."
            self.board_canvas.itemconfig(self.board_elements[tag]["child_id"], text=preview)
            view_win.destroy()
    
        def push_to_notepad():
            self.text_area.delete(1.0, END)
            self.text_area.insert(END, txt_box.get(1.0, END).strip())
            showinfo("BioGenio", "Текст отправлен в Блокнот!")
    
        ttk.Button(btn_frame, text="Применить изменения", command=save_changes, style="Orange.TButton").pack(side=LEFT, expand=True, fill=X, padx=2)
        ttk.Button(btn_frame, text="Экспорт в Блокнот", command=push_to_notepad, style="Mint.TButton").pack(side=RIGHT, expand=True, fill=X, padx=2)

    def create_genetics_tab(self):
        genetics_frame = ttk.Frame(self.notebook)
        self.notebook.add(genetics_frame, text="🧬 Генетика")
        
        sub_notebook = ttk.Notebook(genetics_frame)
        sub_notebook.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # --- Вкладка: Буквенное скрещивание ---
        cross_frame = ttk.Frame(sub_notebook)
        sub_notebook.add(cross_frame, text="Буквенное скрещивание")
        
        input_f = ttk.Frame(cross_frame)
        input_f.pack(fill=X, padx=10, pady=5)
        
        ttk.Label(input_f, text="Родитель 1:").grid(row=0, column=0, padx=5)
        self.parent1_ent = ttk.Entry(input_f, width=15)
        self.parent1_ent.insert(0, "АаБб")
        self.parent1_ent.grid(row=0, column=1, padx=5)
        
        ttk.Label(input_f, text="Родитель 2:").grid(row=1, column=0, padx=5)
        self.parent2_ent = ttk.Entry(input_f, width=15)
        self.parent2_ent.insert(0, "АаБб")
        self.parent2_ent.grid(row=1, column=1, padx=5)
        
        self.btn_cross = ttk.Button(input_f, text="Скрестить", command=self.calculate_crosses, style="Mint.TButton")
        self.btn_cross.grid(row=0, column=2, rowspan=2, padx=10)
        
        cross_txt_container = ttk.Frame(cross_frame)
        cross_txt_container.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        cross_scroll = ttk.Scrollbar(cross_txt_container)
        cross_scroll.pack(side=RIGHT, fill=Y)
        
        self.cross_result = Text(cross_txt_container, height=12, font=("Courier New", 18), yscrollcommand=cross_scroll.set)
        self.cross_result.pack(fill=BOTH, expand=True)
        cross_scroll.config(command=self.cross_result.yview)
        
        # --- Вкладка: Группы крови ---
        blood_frame = ttk.Frame(sub_notebook)
        sub_notebook.add(blood_frame, text="Группы крови")
        
        blood_input = ttk.Frame(blood_frame)
        blood_input.pack(fill=X, padx=10, pady=5)
        
        blood_options = ["I (0)", "II (A)", "III (B)", "IV (AB)"]
        rh_options = ["+", "-"]
        
        ttk.Label(blood_input, text="Мать:").grid(row=0, column=0)
        self.mother_blood = ttk.Combobox(blood_input, values=blood_options, state="readonly", width=7)
        self.mother_blood.current(0)
        self.mother_blood.grid(row=0, column=1, padx=2)
        
        self.mother_rh = ttk.Combobox(blood_input, values=rh_options, state="readonly", width=3)
        self.mother_rh.current(0)
        self.mother_rh.grid(row=0, column=2, padx=2)
        
        ttk.Label(blood_input, text="Отец:").grid(row=1, column=0)
        self.father_blood = ttk.Combobox(blood_input, values=blood_options, state="readonly", width=7)
        self.father_blood.current(0)
        self.father_blood.grid(row=1, column=1, padx=2)
        
        self.father_rh = ttk.Combobox(blood_input, values=rh_options, state="readonly", width=3)
        self.father_rh.current(0)
        self.father_rh.grid(row=1, column=2, padx=2)
        
        self.btn_blood = ttk.Button(blood_input, text="Рассчитать кровь", command=self.calculate_blood, style="Mint.TButton")
        self.btn_blood.grid(row=0, column=3, rowspan=2, padx=10)
        
        blood_txt_container = ttk.Frame(blood_frame)
        blood_txt_container.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        blood_scroll = ttk.Scrollbar(blood_txt_container)
        blood_scroll.pack(side=RIGHT, fill=Y)
        
        self.blood_result = Text(blood_txt_container, height=12, font=("Courier New", 18), yscrollcommand=blood_scroll.set)
        self.blood_result.pack(fill=BOTH, expand=True)
        blood_scroll.config(command=self.blood_result.yview)
        
        # --- Вкладка: Фенотипы ---
        rafeno_frame = ttk.Frame(sub_notebook)
        sub_notebook.add(rafeno_frame, text="Фенотипы")
        
        rafeno_input = ttk.Frame(rafeno_frame)
        rafeno_input.pack(fill=X, padx=10, pady=5)
        
        ttk.Label(rafeno_input, text="Родитель 1:").grid(row=0, column=0, padx=5, sticky=W)
        self.rafeno_p1 = ttk.Entry(rafeno_input, width=15, font=("Courier New", 12))
        self.rafeno_p1.insert(0, "АаБб")
        self.rafeno_p1.grid(row=0, column=1, padx=5, pady=2)
        self.rafeno_p1.bind("<KeyRelease>", self.update_rafeno_selectors)
        
        ttk.Label(rafeno_input, text="Родитель 2:").grid(row=1, column=0, padx=5, sticky=W)
        self.rafeno_p2 = ttk.Entry(rafeno_input, width=15, font=("Courier New", 12))
        self.rafeno_p2.insert(0, "АаБб")
        self.rafeno_p2.grid(row=1, column=1, padx=5, pady=2)
        
        self.btn_rafeno = ttk.Button(rafeno_input, text="Рассчитать фенотипы", command=self.calculate_rafenotypes, style="Mint.TButton")
        self.btn_rafeno.grid(row=0, column=2, rowspan=2, padx=15, sticky=NS)
        
        self.rafeno_modes_frame = ttk.LabelFrame(rafeno_frame, text="Параметры локусов (ПД / НД / КД)")
        self.rafeno_modes_frame.pack(fill=X, padx=10, pady=5)
        self.rafeno_combos = []

        rafeno_txt_container = ttk.Frame(rafeno_frame)
        rafeno_txt_container.pack(fill=BOTH, expand=True, padx=10, pady=5)
    
        rafeno_scroll = ttk.Scrollbar(rafeno_txt_container)
        rafeno_scroll.pack(side=RIGHT, fill=Y)
    
        self.rafeno_result = Text(rafeno_txt_container, height=12, font=("Courier New", 18), yscrollcommand=rafeno_scroll.set)
        self.rafeno_result.pack(fill=BOTH, expand=True)
        rafeno_scroll.config(command=self.rafeno_result.yview)

        # --- Вкладка: Расчет гамет ---
        gamete_frame = ttk.Frame(sub_notebook)
        sub_notebook.add(gamete_frame, text="Расчет гамет")
    
        gamete_input = ttk.Frame(gamete_frame)
        gamete_input.pack(fill=X, padx=10, pady=5)
    
        ttk.Label(gamete_input, text="Генотип организма:").pack(side=LEFT, padx=5)
    
        self.gamete_ent = ttk.Entry(gamete_input, width=30, font=("Courier New", 14))
        self.gamete_ent.pack(side=LEFT, padx=5, fill=X, expand=True)
        self.gamete_ent.insert(0, "aaBbCcDDeeffgg")
        self.gamete_ent.bind("<KeyRelease>", lambda e: self.calculate_gametes())
    
        self.btn_gamete = ttk.Button(gamete_input, text="Получить гаметы", command=self.calculate_gametes, style="Mint.TButton")
        self.btn_gamete.pack(side=LEFT, padx=5)
    
        gamete_txt_container = ttk.Frame(gamete_frame)
        gamete_txt_container.pack(fill=BOTH, expand=True, padx=10, pady=5)
    
        gamete_scroll = ttk.Scrollbar(gamete_txt_container)
        gamete_scroll.pack(side=RIGHT, fill=Y)
    
        self.gamete_result = Text(gamete_txt_container, height=12, font=("Courier New", 18), yscrollcommand=gamete_scroll.set)
        self.gamete_result.pack(fill=BOTH, expand=True)
        gamete_scroll.config(command=self.gamete_result.yview)
        
        # --- Вкладка: Последовательность (ДНК / иРНК / Пептид) ---
        seq_frame = ttk.Frame(sub_notebook)
        sub_notebook.add(seq_frame, text="Последовательность")

        seq_input = ttk.Frame(seq_frame)
        seq_input.pack(fill=X, padx=10, pady=5)

        ttk.Label(seq_input, text="Цепь ДНК / иРНК (5'→3'):").pack(side=LEFT, padx=5)
        self.seq_ent = ttk.Entry(seq_input, font=("Courier New", 13))
        self.seq_ent.pack(side=LEFT, fill=X, expand=True, padx=5)
        self.seq_ent.insert(0, "GCAAUGGCUUUUGGUUGAUAA")

        ttk.Button(seq_input, text="📊 Анализ нуклеотидов", command=self.analyze_sequence, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(seq_input, text="🧬 Расчёт пептида", command=self.calculate_peptide, style="Orange.TButton").pack(side=LEFT, padx=3)
        ttk.Button(seq_input, text="🎡 Колесо генкода", command=self.open_codon_wheel_window, style="Mint.TButton").pack(side=LEFT, padx=3)

        seq_txt_container = ttk.Frame(seq_frame)
        seq_txt_container.pack(fill=BOTH, expand=True, padx=10, pady=5)

        seq_scroll = ttk.Scrollbar(seq_txt_container)
        seq_scroll.pack(side=RIGHT, fill=Y)

        self.seq_result = Text(seq_txt_container, height=12, font=("Courier New", 15), wrap=WORD, yscrollcommand=seq_scroll.set)
        self.seq_result.pack(fill=BOTH, expand=True)
        seq_scroll.config(command=self.seq_result.yview)

        self.root.after(200, self.update_rafeno_selectors)

    def update_rafeno_selectors(self, event=None):
        for child in self.rafeno_modes_frame.winfo_children(): 
            child.destroy()
        self.rafeno_combos.clear()
        g1 = self.rafeno_p1.get().strip()
        if not g1 or len(g1) % 2 != 0: 
            return
        for i in range(len(g1) // 2):
            locus_char = g1[i * 2].upper()
            ttk.Label(self.rafeno_modes_frame, text=f"Локус {locus_char}:").pack(side=LEFT, padx=(10, 2), pady=5)
            combo = ttk.Combobox(self.rafeno_modes_frame, values=["ПД", "НД", "КД"], state="readonly", width=5)
            combo.current(0)
            combo.pack(side=LEFT, padx=2, pady=5)
            self.rafeno_combos.append((locus_char, combo))

    def calculate_crosses(self):
        g1, g2 = self.parent1_ent.get().strip(), self.parent2_ent.get().strip()
        horror_words = {"hello", "hell", "хелло", "хелл"}
        
        if (g1.lower() in horror_words) or (g2.lower() in horror_words):
            self.cross_result.delete(1.0, END)
            self.cross_result.insert(END, "--- СИСТЕМНАЯ АНОМАЛИЯ VI ---\n\n Генотип: HELL-0     -> 100.0%\n\n STATUS: Ошибки тоже ошибаются.")
            # Через 1.2 секунды вызываем окно с красной кнопкой
            self.root.after(1200, self.trigger_horror_gate)
            return
        
        if not g1 or not g2:
            showerror("ERROR-I", "Сбой эмуляции: Обнаружен пустой генотип родителя!")
            return
            
        if len(g1) != len(g2) or len(g1) % 2 != 0:
            showerror("ERROR-II", "Сбой эмуляции: Генотипы должны быть четными и равными по длине!")
            return
            
        if sorted(g1.lower()) != sorted(g2.lower()):
            showerror("ERROR-IV", "Сбой эмуляции: Родители должны иметь одинаковый набор локусов!")
            return
            
        p1 = [g1[i:i+2] for i in range(0, len(g1), 2)]
        p2 = [g2[i:i+2] for i in range(0, len(g2), 2)]
        
        gam1 = ["".join(x) for x in product(*[list(p) for p in p1])]
        gam2 = ["".join(x) for x in product(*[list(p) for p in p2])]
        
        res = []
        for a, b in product(gam1, gam2):
            child = ""
            for char1, char2 in zip(a, b):
                allele_pair = sorted([char1, char2], key=lambda x: (not x.isupper(), x))
                child += "".join(allele_pair)
            res.append(child)
            
        self.cross_result.delete(1.0, END)
        self.cross_result.insert(END, f"Всего комбинаций в решетке Пеннета: {len(res)}\nКоличество вариантов генотипов:   {len(set(res))}\n\n--- РАСЩЕПЛЕНИЕ ПО ГЕНОТИПАМ ---\n")
        
        for geno in sorted(set(res)):
            self.cross_result.insert(END, f" Генотип: {geno:<10} -> {(res.count(geno) / len(res)) * 100:.1f}%\n")

    def calculate_rafenotypes(self):
        g1, g2 = self.rafeno_p1.get().strip(), self.rafeno_p2.get().strip()
        
        if not g1 or not g2 or len(g1) != len(g2) or len(g1) % 2 != 0 or sorted(g1.lower()) != sorted(g2.lower()):
            showerror("Ошибка", "Проверьте корректность ввода генотипов!")
            return
            
        modes = {locus_char: combo.get() for locus_char, combo in self.rafeno_combos}
        p1 = [g1[i:i+2] for i in range(0, len(g1), 2)]
        p2 = [g2[i:i+2] for i in range(0, len(g2), 2)]
        
        gam1 = ["".join(x) for x in product(*[list(p) for p in p1])]
        gam2 = ["".join(x) for x in product(*[list(p) for p in p2])]
        
        phenotypes_list = []
        for a, b in product(gam1, gam2):
            child_pheno_parts = []
            for idx in range(len(a)):
                pair_str = "".join(sorted([a[idx], b[idx]], key=lambda x: (not x.isupper(), x)))
                locus_letter = pair_str[0].upper()
                mode = modes.get(locus_letter, "ПД")
                
                if mode == "ПД":
                    child_pheno_parts.append(f"[{locus_letter}-Дом]" if (pair_str[0].isupper()) else f"[{locus_letter.lower()}-Рец]")
                elif mode == "НД":
                    if pair_str[0].isupper() and pair_str[1].isupper(): 
                        child_pheno_parts.append(f"[{locus_letter}-Дом]")
                    elif pair_str[0].isupper(): 
                        child_pheno_parts.append(f"[{locus_letter}-Промежут]")
                    else: 
                        child_pheno_parts.append(f"[{locus_letter.lower()}-Рец]")
                elif mode == "КД":
                    if pair_str[0].isupper() and pair_str[1].isupper(): 
                        child_pheno_parts.append(f"[{locus_letter}-Дом]")
                    elif pair_str[0].isupper(): 
                        child_pheno_parts.append(f"[{locus_letter}+{locus_letter.lower()}-Сопроявл]")
                    else: 
                        child_pheno_parts.append(f"[{locus_letter.lower()}-Рец]")
                        
            phenotypes_list.append(" • ".join(child_pheno_parts))
            
        self.rafeno_result.delete(1.0, END)
        self.rafeno_result.insert(END, f"Всего комбинаций в решетке Пеннета: {len(phenotypes_list)}\nКоличество вариантов фенотипов:   {len(set(phenotypes_list))}\n\n--- РАСЩЕПЛЕНИЕ ПО ФЕНОТИПАМ ---\n")
        
        for pheno in sorted(set(phenotypes_list)):
            self.rafeno_result.insert(END, f" Фенотип: {pheno:<40} -> {(phenotypes_list.count(pheno) / len(phenotypes_list)) * 100:.1f}%\n")

    def calculate_blood(self):
        b_alleles = {"I (0)": [("0", "0")], "II (A)": [("A", "A"), ("A", "0")], "III (B)": [("B", "B"), ("B", "0")], "IV (AB)": [("A", "B")]}
        r_alleles = {"+": [("+", "+"), ("+", "-")], "-": [("-", "-")]}
        
        mb, mr, fb, fr = b_alleles[self.mother_blood.get()], r_alleles[self.mother_rh.get()], b_alleles[self.father_blood.get()], r_alleles[self.father_rh.get()]
        res = []
        
        for b1, r1, b2, r2 in product(mb, mr, fb, fr):
            for a1, a2 in product(b1, b2):
                for rh1, rh2 in product(r1, r2):
                    pair = sorted([a1, a2])
                    t = "I (0)" if pair == ['0', '0'] else ("IV (AB)" if 'A' in pair and 'B' in pair else ("II (A)" if 'A' in pair else "III (B)"))
                    res.append((t, "+" if '+' in [rh1, rh2] else "-"))
                    
        self.blood_result.delete(1.0, END)
        self.blood_result.insert(END, "--- ВЕРОЯТНОСТЬ ДЛЯ РЕБЕНКА ---\n\n")
        
        for item in sorted(set(res)):
            self.blood_result.insert(END, f" Группа: {item[0]:<7} Резус: [{item[1]}] -> {res.count(item)/len(res)*100:.1f}%\n")

    def calculate_gametes(self):
        genotype = self.gamete_ent.get().strip().replace(" ", "")
        
        if not genotype or len(genotype) % 2 != 0:
            showerror("Ошибка", "Некорректный генотип!")
            return
            
        loci = [genotype[i:i+2] for i in range(0, len(genotype), 2)]
        hetero_count = sum(1 for locus in loci if locus[0] != locus[1])
        gametes = sorted(["".join(comb) for comb in product(*[list(set(locus)) for locus in loci])])
        
        self.gamete_result.delete(1.0, END)
        self.gamete_result.insert(END, f"--- РЕЗУЛЬТАТЫ ЭМУЛЯЦИИ ГАМЕТОГЕНЕЗА ---\n\n Исходный генотип: {genotype}\n Число гетерозигот (n): {hetero_count}\n Формула: 2^{hetero_count} = {len(gametes)}\n\n Список всех типов гамет:\n")
        
        for idx, gamete in enumerate(gametes, 1): 
            self.gamete_result.insert(END, f"  {idx}. {gamete}\n")
            
    def normalize_sequence(self):
        """Очищает цепь и переводит русские буквы (А, Т, У, Г, Ц) в латиницу (A, T, U, G, C)"""
        raw = self.seq_ent.get().strip().upper()
        for ch in [" ", "-", "5'", "3'", "5’", "3’", "\n", "\t"]:
            raw = raw.replace(ch, "")
        ru_to_en = str.maketrans("АТУГЦ", "ATUGC")
        seq = raw.translate(ru_to_en)
        if not seq:
            showerror("Ошибка", "Введите нуклеотидную последовательность!")
            return None
        if not set(seq).issubset({"A", "T", "U", "G", "C"}):
            showerror("Ошибка", "Допустимы только нуклеотиды A, T, U, G, C (или А, Т, У, Г, Ц)!")
            return None
        if "T" in seq and "U" in seq:
            showerror("Ошибка", "В одной цепи не могут одновременно быть Тимин (T) и Урацил (U)!")
            return None
        return seq

    def analyze_sequence(self):
        """Подсчёт процентов каждого нуклеотида и связей А=Т(У) / Г≡Ц"""
        seq = self.normalize_sequence()
        if not seq:
            return

        is_rna = "U" in seq
        seq_type = "РНК (иРНК)" if is_rna else "ДНК (смысловая цепь 5'→3')"
        total = len(seq)

        a_cnt = seq.count("A")
        tu_cnt = seq.count("U") if is_rna else seq.count("T")
        g_cnt = seq.count("G")
        c_cnt = seq.count("C")

        tu_label = "U (Урацил)" if is_rna else "T (Тимин) "
        at_bonds_pct = ((a_cnt + tu_cnt) / total) * 100
        gc_bonds_pct = ((g_cnt + c_cnt) / total) * 100

        dna_seq = seq.replace("U", "T")
        comp_dna = dna_seq.translate(str.maketrans("ATGC", "TACG"))

        self.seq_result.delete(1.0, END)
        self.seq_result.insert(END, "--- АНАЛИЗ НУКЛЕОТИДНОЙ ПОСЛЕДОВАТЕЛЬНОСТИ ---\n\n")
        self.seq_result.insert(END, f" Тип молекулы: {seq_type}\n")
        self.seq_result.insert(END, f" Длина цепи:   {total} нукл.\n\n")

        self.seq_result.insert(END, " Состав нуклеотидов:\n")
        self.seq_result.insert(END, f"  • A (Аденин)  : {a_cnt:<4} -> {(a_cnt / total) * 100:.1f}%\n")
        self.seq_result.insert(END, f"  • {tu_label}: {tu_cnt:<4} -> {(tu_cnt / total) * 100:.1f}%\n")
        self.seq_result.insert(END, f"  • G (Гуанин)  : {g_cnt:<4} -> {(g_cnt / total) * 100:.1f}%\n")
        self.seq_result.insert(END, f"  • C (Цитозин) : {c_cnt:<4} -> {(c_cnt / total) * 100:.1f}%\n\n")

        self.seq_result.insert(END, " Соотношение связей:\n")
        self.seq_result.insert(END, f"  • Связи A=T(U) : {at_bonds_pct:.1f}%\n")
        self.seq_result.insert(END, f"  • Связи G≡C    : {gc_bonds_pct:.1f}%\n\n")

        if not is_rna:
            self.seq_result.insert(END, f" Комплементарная цепь ДНК (3'→5'):\n  {comp_dna}\n")
            
    def open_codon_wheel_window(self):
        """Открывает интерактивное колесо генетического кода и Гадание по методу Ю.П.К."""
        import math

        wheel_win = Toplevel(self.root)
        wheel_win.title("🎡 Колесо генетического кода & Гадание Ю.П.К. (иРНК 5' → 3')")
        wheel_win.geometry("1120x700")
        wheel_win.resizable(False, False)
        wheel_win.transient(self.root)

        is_horror = getattr(self, "horror_active", False)
        bg_col = "#080000" if is_horror else "#0e1713"
        card_col = "#180000" if is_horror else "#16261f"
        fg_col = "#ff2a2a" if is_horror else "#33ff99"
        text_col = "#ffcccc" if is_horror else "#e2f7eb"
        wheel_win.config(bg=bg_col)

        main_row = Frame(wheel_win, bg=bg_col)
        main_row.pack(fill=BOTH, expand=True, padx=12, pady=12)

        # ================= ЛЕВАЯ ЧАСТЬ: КОЛЕСО ГЕНКОДА =================
        left_col = Frame(main_row, bg=bg_col)
        left_col.pack(side=LEFT, fill=Y)

        info_lbl = Label(
            left_col,
            text="Кликните по сектору или бросьте кубик D4 справа (чтение от центра 5' к краю 3')",
            font=("Courier New", 9, "bold"),
            bg=bg_col,
            fg=fg_col,
            wraplength=600
        )
        info_lbl.pack(pady=(0, 6))

        c_size = 610
        cx, cy = c_size // 2, c_size // 2
        w_canvas = Canvas(
            left_col, width=c_size, height=c_size,
            bg="#ffffff" if not is_horror else "#1a0000",
            highlightthickness=2, highlightbackground=fg_col
        )
        w_canvas.pack()

        # ================= ПРАВАЯ ЧАСТЬ: ГАДАНИЕ Ю.П.К. =================
        right_col = Frame(main_row, bg=card_col, highlightbackground=fg_col, highlightthickness=1, padx=14, pady=12)
        right_col.pack(side=RIGHT, fill=BOTH, expand=True, padx=(14, 0))

        Label(
            right_col,
            text="🔮 ГАДАНИЕ ПО КОЛЕСУ ГЕНКОДА",
            font=("Courier New", 12, "bold"),
            bg=card_col,
            fg=fg_col
        ).pack(pady=(0, 4))

        Label(
            right_col,
            text="1 = У  |  2 = Ц  |  3 = А  |  4 = Г",
            font=("Courier New", 9, "bold"),
            bg=card_col,
            fg="#ffd700" if not is_horror else "#ff6666"
        ).pack(pady=(0, 8))

        Label(right_col, text="Ваш вопрос или запрос на совет дня:", font=("Arial", 9), bg=card_col, fg=text_col).pack(anchor=W)
        q_ent = Entry(right_col, font=("Courier New", 10), bg=bg_col, fg=text_col, insertbackground=fg_col)
        q_ent.pack(fill=X, pady=(2, 8))
        q_ent.insert(0, "Что меня ждёт сегодня?")

        dice_lbl = Label(
            right_col,
            text="Кубик D4: [ ? ] — [ ? ] — [ ? ]  →  Триплет: ---",
            font=("Courier New", 10, "bold"),
            bg=card_col,
            fg=fg_col
        )
        dice_lbl.pack(pady=4)

        fortune_box = Text(
            right_col,
            wrap=WORD,
            font=("Courier New", 10),
            bg=bg_col,
            fg=text_col,
            height=18,
            highlightthickness=1,
            highlightbackground=fg_col,
            padx=8,
            pady=8
        )
        fortune_box.pack(fill=BOTH, expand=True, pady=8)

        rules_intro = (
            "ПРАВИЛА:\n"
            "1. Задайте вопрос о будущем или попросите совет дня.\n"
            "2. Трижды бросьте 4-гранный кубик (1=У, 2=Ц, 3=А, 4=Г).\n"
            "3. Двигайтесь от центра 5' к краю 3' и читайте трактовку.\n"
            "4. Если выпал стоп-кодон УАГ — одарите гадальщика и перебросьте!\n\n"
            "Нажмите «🎲 Бросить кубик D4» или выберите любой триплет на колесе."
        )
        fortune_box.insert(END, rules_intro)
        fortune_box.config(state=DISABLED)

        # Полная база трактовок (23 варианта на все 64 кодона)
        divination_data = {
            "AUG": ("Метионин (АУГ — Старт, 1/64)", "Вас ожидает событие, которое изменит вашу жизнь, или по крайней мере начнёт новую."),
            "UGG": ("Триптофан (УГГ, 1/64)", "Вы станете очень сильным в этот момент времени, возможно вам стоит сделать что-то крупное, взять судьбу в свои руки и одарить гадальщика."),
            "UAA": ("Стоп-кодон Охра (УАА, 1/64)", "Вас ждёт довольно сказывающееся на вас событие."),
            "UAG": ("Стоп-кодон Янтарь (УАГ, 1/64)", "Это как АУГ только наоборот. Вас может ждать раскол и неприятные события, одарите гадальщика и перегадайте что-нибудь нормальное, помните: ВЫ САМИ НЕСЕТЕ ОТВЕСТВЕННОСТЬ ЗА СУДЬБУ!!"),
            "UGA": ("Стоп-кодон Опал (УГА, 1/64)", "Скрытые возможности, возможно стоит пересмотреть свою жизнь, подвести итоги и оценить свою ситуацию."),

            "AAU": ("Аспарагин (ААУ, ААЦ, 2/64)", "Расслабьтесь, стресс это лишнее."),
            "AAC": ("Аспарагин (ААУ, ААЦ, 2/64)", "Расслабьтесь, стресс это лишнее."),
            "GAU": ("Аспартат (ГАУ, ГАЦ, 2/64)", "Мир, как змея вокруг вас, не бойтесь принимать решения."),
            "GAC": ("Аспартат (ГАУ, ГАЦ, 2/64)", "Мир, как змея вокруг вас, не бойтесь принимать решения."),
            "CAU": ("Гистидин (ЦАУ, ЦАЦ, 2/64)", "Возможно стоит пересмотреть все ваши связи и задать себе вопрос: «Кто ваш настоящий друг?»"),
            "CAC": ("Гистидин (ЦАУ, ЦАЦ, 2/64)", "Возможно стоит пересмотреть все ваши связи и задать себе вопрос: «Кто ваш настоящий друг?»"),
            "GAA": ("Глутамат (ГАА, ГАГ, 2/64)", "Возможно вы переоцениваете реальность, успокойтесь и примите её такой, какая она есть."),
            "GAG": ("Глутамат (ГАА, ГАГ, 2/64)", "Возможно вы переоцениваете реальность, успокойтесь и примите её такой, какая она есть."),
            "CAA": ("Глутамин (ЦАА, ЦАГ, 2/64)", "Вы много стараетесь, сегодня уделите время себе, включите Isolated Inhale на мирной сложности и расслабьтесь."),
            "CAG": ("Глутамин (ЦАА, ЦАГ, 2/64)", "Вы много стараетесь, сегодня уделите время себе, включите Isolated Inhale на мирной сложности и расслабьтесь.\n\n[АРХИВ Ю.П.К.]: Именно это предсказание впервые выпало товарищу [ШИФРОВКА] Глутамину"),
            "AAA": ("Лизин (ААА, ААГ, 2/64)", "Вас ждёт активная борьба или моральная битва. Подготовьтесь..."),
            "AAG": ("Лизин (ААА, ААГ, 2/64)", "Вас ждёт активная борьба или моральная битва. Подготовьтесь..."),
            "UAU": ("Тирозин (УАУ, УАЦ, 2/64)", "Радуйтесь жизни и любите свой организм, он удивителен..."),
            "UAC": ("Тирозин (УАУ, УАЦ, 2/64)", "Радуйтесь жизни и любите свой организм, он удивителен..."),
            "UUU": ("Фенилаланин (УУУ, УУЦ, 2/64)", "Яркие эмоции и энергия."),
            "UUC": ("Фенилаланин (УУУ, УУЦ, 2/64)", "Яркие эмоции и энергия."),
            "UGU": ("Цистеин (УГУ, УГЦ, 2/64)", "Возможно вы можете найти крепкую дружбу или верность, а может легкий «серный» привкус интриг."),
            "UGC": ("Цистеин (УГУ, УГЦ, 2/64)", "Возможно вы можете найти крепкую дружбу или верность, а может легкий «серный» привкус интриг."),

            "AUU": ("Изолейцин (АУУ, АУЦ, АУА, 3/64)", "Возможно вас ждёт обман и немного неудачи."),
            "AUC": ("Изолейцин (АУУ, АУЦ, АУА, 3/64)", "Возможно вас ждёт обман и немного неудачи."),
            "AUA": ("Изолейцин (АУУ, АУЦ, АУА, 3/64)", "Возможно вас ждёт обман и немного неудачи."),

            "GCU": ("Аланин (ГЦУ, ГЦЦ, ГЦА, ГЦГ, 4/64)", "Радуйтесь, вы один из тех лохов, который считает что попал на что-то крутое."),
            "GCC": ("Аланин (ГЦУ, ГЦЦ, ГЦА, ГЦГ, 4/64)", "Радуйтесь, вы один из тех лохов, который считает что попал на что-то крутое."),
            "GCA": ("Аланин (ГЦУ, ГЦЦ, ГЦА, ГЦГ, 4/64)", "Радуйтесь, вы один из тех лохов, который считает что попал на что-то крутое."),
            "GCG": ("Аланин (ГЦУ, ГЦЦ, ГЦА, ГЦГ, 4/64)", "Радуйтесь, вы один из тех лохов, который считает что попал на что-то крутое."),
            "GUU": ("Валин (ГУУ, ГУЦ, ГУА, ГУГ, 4/64)", "Не валите на себя вину."),
            "GUC": ("Валин (ГУУ, ГУЦ, ГУА, ГУГ, 4/64)", "Не валите на себя вину."),
            "GUA": ("Валин (ГУУ, ГУЦ, ГУА, ГУГ, 4/64)", "Не валите на себя вину."),
            "GUG": ("Валин (ГУУ, ГУЦ, ГУА, ГУГ, 4/64)", "Не валите на себя вину."),
            "GGU": ("Глицин (ГГУ, ГГЦ, ГГА, ГГГ, 4/64)", "Возможно, вы просто очень любите букву Г, тут ничего особенного, съешьте что-нибудь сладенькое и выпейте чаю."),
            "GGC": ("Глицин (ГГУ, ГГЦ, ГГА, ГГГ, 4/64)", "Возможно, вы просто очень любите букву Г, тут ничего особенного, съешьте что-нибудь сладенькое и выпейте чаю."),
            "GGA": ("Глицин (ГГУ, ГГЦ, ГГА, ГГГ, 4/64)", "Возможно, вы просто очень любите букву Г, тут ничего особенного, съешьте что-нибудь сладенькое и выпейте чаю."),
            "GGG": ("Глицин (ГГУ, ГГЦ, ГГА, ГГГ, 4/64)", "Возможно, вы просто очень любите букву Г, тут ничего особенного, съешьте что-нибудь сладенькое и выпейте чаю."),
            "CCU": ("Пролин (ЦЦУ, ЦЦЦ, ЦЦА, ЦЦГ, 4/64)", "Удивление может вас настигнуть."),
            "CCC": ("Пролин (ЦЦУ, ЦЦЦ, ЦЦА, ЦЦГ, 4/64)", "Удивление может вас настигнуть."),
            "CCA": ("Пролин (ЦЦУ, ЦЦЦ, ЦЦА, ЦЦГ, 4/64)", "Удивление может вас настигнуть."),
            "CCG": ("Пролин (ЦЦУ, ЦЦЦ, ЦЦА, ЦЦГ, 4/64)", "Удивление может вас настигнуть."),
            "ACU": ("Треонин (АЦУ, АЦЦ, АЦА, АЦГ, 4/64)", "Вы можете чувствовать себя в полной организменной безопасности. Насладитесь уютом жизни..."),
            "ACC": ("Треонин (АЦУ, АЦЦ, АЦА, АЦГ, 4/64)", "Вы можете чувствовать себя в полной организменной безопасности. Насладитесь уютом жизни..."),
            "ACA": ("Треонин (АЦУ, АЦЦ, АЦА, АЦГ, 4/64)", "Вы можете чувствовать себя в полной организменной безопасности. Насладитесь уютом жизни..."),
            "ACG": ("Треонин (АЦУ, АЦЦ, АЦА, АЦГ, 4/64)", "Вы можете чувствовать себя в полной организменной безопасности. Насладитесь уютом жизни..."),

            "CGU": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "CGC": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "CGA": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "CGG": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "AGA": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "AGG": ("Аргинин (ЦГУ, ЦГЦ, ЦГА, ЦГГ, АГА, АГГ, 6/64)", "Поздравляем, вас ждёт приятный, немного обыденный и заурядный момент вашей жизни."),
            "UUA": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "UUG": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "CUU": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "CUC": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "CUA": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "CUG": ("Лейцин (УУА, УУГ, ЦУУ, ЦУЦ, ЦУА, ЦУГ, 6/64)", "Вполне возможно что вам будет приятно и тепло после этого момента и вам может повезти."),
            "UCU": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт..."),
            "UCC": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт..."),
            "UCA": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт..."),
            "UCG": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт..."),
            "AGU": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт..."),
            "AGC": ("Серин (УЦУ, УЦЦ, УЦА, УЦГ, АГУ, АГЦ, 6/64)", "Вас ждёт мягкий момент вашей жизни, возможно что-то проснётся в вас, возможно что-то уснёт...")
        }

        bases_order = ["U", "C", "A", "G"]
        base_colors = {"G": "#7bb6d9", "U": "#8ec685", "C": "#f2e86d", "A": "#e07a9a"}
        en_to_ru = str.maketrans("UCAG", "УЦАГ")
        sector_arcs = {}

        def show_fortune(codon, dice_rolls=None):
            ru_codon = codon.translate(en_to_ru)
            title, meaning = divination_data.get(codon, ("Неизвестный кодон", ""))

            for c_key, (arc_id, orig_bg) in sector_arcs.items():
                w_canvas.itemconfig(arc_id, fill=orig_bg, width=1, outline="#222222")
            if codon in sector_arcs:
                arc_id, _ = sector_arcs[codon]
                w_canvas.itemconfig(arc_id, fill="#ff4444" if is_horror else "#ffdf4d", width=3, outline="#cc0000")

            if dice_rolls:
                d_str = " — ".join([f"{num}({b.translate(en_to_ru)})" for num, b in dice_rolls])
                dice_lbl.config(text=f"Кубик D4: {d_str}  →  Триплет: {ru_codon} ({codon})")
            else:
                dice_lbl.config(text=f"Выбран сектор колеса  →  Триплет: {ru_codon} ({codon})")

            info_lbl.config(text=f"5'-{ru_codon}-3' ({codon}) → {title}")

            q_text = q_ent.get().strip()
            fortune_box.config(state=NORMAL)
            fortune_box.delete(1.0, END)
            if q_text:
                fortune_box.insert(END, f"Вопрос: «{q_text}»\n")
            fortune_box.insert(END, f"Выпавший кодон: 5'-{ru_codon}-3' ({codon})\n")
            fortune_box.insert(END, "========================================\n\n")
            fortune_box.insert(END, f"{title}\n\n{meaning}\n")
            fortune_box.config(state=DISABLED)

        def roll_d4_fortune():
            d4_map = {1: "U", 2: "C", 3: "A", 4: "G"}
            rolls = [(r := random.randint(1, 4), d4_map[r]) for _ in range(3)]
            show_fortune("".join(b for _, b in rolls), dice_rolls=rolls)

        Button(
            right_col, text="🎲 БРОСИТЬ КУБИК D4 (ГАДАТЬ)",
            font=("Courier New", 11, "bold"),
            bg="#b30000" if is_horror else "#1f7a4c", fg="white",
            activebackground="#ff2a2a" if is_horror else "#2eb872", activeforeground="white",
            bd=1, relief=RAISED, cursor="hand2", pady=8, command=roll_d4_fortune
        ).pack(fill=X, pady=(2, 0))

        def draw_ring_sector(r_in, r_out, start_deg, extent_deg, fill_col, label_txt, font_sz, codon_hint="", rotate_text=False):
            tk_start = 90 - start_deg - extent_deg
            item_id = w_canvas.create_arc(
                cx - r_out, cy - r_out, cx + r_out, cy + r_out,
                start=tk_start, extent=extent_deg, fill=fill_col, outline="#222222", width=1
            )
            mid_deg = start_deg + extent_deg / 2
            mid_rad = math.radians(mid_deg)
            r_mid = (r_in + r_out) / 2
            tx = cx + r_mid * math.sin(mid_rad)
            ty = cy - r_mid * math.cos(mid_rad)

            # Поворачиваем текст вдоль луча на внешнем кольце, чтобы слова не налезали друг на друга
            angle = 0
            if rotate_text:
                angle = 90 - mid_deg
                if 180 < (mid_deg % 360) < 360:
                    angle += 180

            txt_id = w_canvas.create_text(tx, ty, text=label_txt, font=("Arial", font_sz, "bold"), fill="#111111", angle=angle)
            if codon_hint:
                for obj in (item_id, txt_id):
                    w_canvas.tag_bind(obj, "<Button-1>", lambda e, c=codon_hint: show_fortune(c))
                    w_canvas.tag_bind(obj, "<Enter>", lambda e, c=codon_hint: info_lbl.config(text=f"Выбрать: 5'-{c.translate(en_to_ru)}-3' ({c})"))
            return item_id

        # ВАЖНО: Рисуем от ВНЕШНЕГО кольца к ВНУТРЕННЕМУ, чтобы меньшие круги не перекрывались большими!
        # 4. Внешнее кольцо аминокислот (64 сектора)
        for i, b1 in enumerate(bases_order):
            for j, b2 in enumerate(bases_order):
                ang2 = i * 90 + j * 22.5
                for k, b3 in enumerate(bases_order):
                    ang3 = ang2 + k * 5.625
                    codon = b1 + b2 + b3
                    raw_title, _ = divination_data[codon]
                    short_name = raw_title.split(" (")[0]
                    if "Стоп" in short_name:
                        short_name = "■ STOP"
                    elif codon == "AUG":
                        short_name = "▶ Met"
                    outer_bg = "#f7f7f7" if "STOP" not in short_name else "#e0e0e0"
                    outer_id = draw_ring_sector(202, 290, ang3, 5.625, outer_bg, short_name, 7, codon_hint=codon, rotate_text=True)
                    sector_arcs[codon] = (outer_id, outer_bg)

        # 3. Третье кольцо (3-й нуклеотид, 64 сектора)
        for i, b1 in enumerate(bases_order):
            for j, b2 in enumerate(bases_order):
                ang2 = i * 90 + j * 22.5
                for k, b3 in enumerate(bases_order):
                    ang3 = ang2 + k * 5.625
                    codon = b1 + b2 + b3
                    draw_ring_sector(155, 202, ang3, 5.625, base_colors[b3], b3.translate(en_to_ru), 7, codon_hint=codon)

        # 2. Второе кольцо (2-й нуклеотид, 16 секторов)
        for i, b1 in enumerate(bases_order):
            for j, b2 in enumerate(bases_order):
                ang2 = i * 90 + j * 22.5
                draw_ring_sector(92, 155, ang2, 22.5, base_colors[b2], b2.translate(en_to_ru), 13)

        # 1. Внутреннее кольцо (1-й нуклеотид, 4 цветных сектора)
        for i, b1 in enumerate(bases_order):
            draw_ring_sector(26, 92, i * 90, 90, base_colors[b1], b1.translate(en_to_ru), 20)

        # Центральный кружок 5'
        w_canvas.create_oval(cx - 26, cy - 26, cx + 26, cy + 26, fill="#ffffff", outline="#cc2222", width=2)
        w_canvas.create_text(cx, cy, text="5'", font=("Arial", 14, "bold"), fill="#cc2222")

    def calculate_peptide(self):
        """Расчёт всех пептидов (ORF) в цепи с подсветкой каждого от AUG до стоп-кодона"""
        seq = self.normalize_sequence()
        if not seq:
            return

        mrna = seq.replace("T", "U")

        codon_table = {
            "UUU": "Phe (F)", "UUC": "Phe (F)", "UUA": "Leu (L)", "UUG": "Leu (L)",
            "UCU": "Ser (S)", "UCC": "Ser (S)", "UCA": "Ser (S)", "UCG": "Ser (S)",
            "UAU": "Tyr (Y)", "UAC": "Tyr (Y)", "UAA": "STOP",    "UAG": "STOP",
            "UGU": "Cys (C)", "UGC": "Cys (C)", "UGA": "STOP",    "UGG": "Trp (W)",

            "CUU": "Leu (L)", "CUC": "Leu (L)", "CUA": "Leu (L)", "CUG": "Leu (L)",
            "CCU": "Pro (P)", "CCC": "Pro (P)", "CCA": "Pro (P)", "CCG": "Pro (P)",
            "CAU": "His (H)", "CAC": "His (H)", "CAA": "Gln (Q)", "CAG": "Gln (Q)",
            "CGU": "Arg (R)", "CGC": "Arg (R)", "CGA": "Arg (R)", "CGG": "Arg (R)",

            "AUU": "Ile (I)", "AUC": "Ile (I)", "AUA": "Ile (I)", "AUG": "Met (M)",
            "ACU": "Thr (T)", "ACC": "Thr (T)", "ACA": "Thr (T)", "ACG": "Thr (T)",
            "AAU": "Asn (N)", "AAC": "Asn (N)", "AAA": "Lys (K)", "AAG": "Lys (K)",
            "AGU": "Ser (S)", "AGC": "Ser (S)", "AGA": "Arg (R)", "AGG": "Arg (R)",

            "GUU": "Val (V)", "GUC": "Val (V)", "GUA": "Val (V)", "GUG": "Val (V)",
            "GCU": "Ala (A)", "GCC": "Ala (A)", "GCA": "Ala (A)", "GCG": "Ala (A)",
            "GAU": "Asp (D)", "GAC": "Asp (D)", "GAA": "Glu (E)", "GAG": "Glu (E)",
            "GGU": "Gly (G)", "GGC": "Gly (G)", "GGA": "Gly (G)", "GGG": "Gly (G)"
        }

        theme_header_color = str(self.style.lookup("TLabelframe.Label", "foreground")).strip()
        is_light = (self.image_bg == "white")
        is_horror = getattr(self, "horror_active", False)

        if is_horror:
            coding_color = "#ff2a2a"
            gray_color = "#772222"
        elif is_light or not theme_header_color or theme_header_color == "black":
            coding_color = "#008a2e"
            gray_color = "#7a7a7a"
        else:
            coding_color = theme_header_color
            gray_color = "#888888" if self.image_bg != "#708090" else "#3a424a"

        self.seq_result.tag_config("non_coding", foreground=gray_color)
        self.seq_result.tag_config("coding", foreground=coding_color, font=("Courier New", 15, "bold"))

        self.seq_result.delete(1.0, END)
        self.seq_result.insert(END, "--- СИНТЕЗ ПЕПТИДА (КОЛЕСО ГЕНЕТИЧЕСКОГО КОДА) ---\n\n")
        self.seq_result.insert(END, " Матрица иРНК (5'→3'):\n  ")

        peptides = []
        pos = 0
        n = len(mrna)

        while pos <= n - 3:
            start_idx = mrna.find("AUG", pos)
            if start_idx == -1:
                # Остаток цепи после последнего стоп-кодона — серый
                self.seq_result.insert(END, mrna[pos:], "non_coding")
                pos = n
                break

            # Некодирующий участок до старт-кодона — серый
            if start_idx > pos:
                self.seq_result.insert(END, mrna[pos:start_idx] + " ", "non_coding")

            coding_triplets = []
            amino_acids = []
            curr = start_idx
            stop_codon = None

            while curr <= n - 3:
                codon = mrna[curr:curr+3]
                aa = codon_table.get(codon, "???")
                coding_triplets.append(codon)
                curr += 3
                if aa == "STOP":
                    stop_codon = codon
                    break
                amino_acids.append(aa)

            # Кодирующая часть (от AUG до стоп-кодона) — яркая
            self.seq_result.insert(END, "-".join(coding_triplets), "coding")
            if curr < n:
                self.seq_result.insert(END, " ", "non_coding")

            peptides.append((amino_acids, stop_codon))
            pos = curr

        if pos < n:
            self.seq_result.insert(END, mrna[pos:], "non_coding")

        self.seq_result.insert(END, "\n\n")
        if not peptides:
            self.seq_result.insert(END, " [!] Старт-кодон AUG (Met) не обнаружен. Трансляция невозможна.\n")
            return
        # --- СЮЖЕТНЫЙ ТРИГГЕР: БЕЛОК КАРАСИН И СИНТЕЗ кДНК -----
        if getattr(self, "horror_active", False) and "AUGUGGAAGCGC" in mrna:
            self.karasin_unlocked = True
            self.seq_result.insert(
                END,
                "====================================================\n"
                " ⚠️ НАЙДЕН БЕЛОК КАРАСИН, ОПАСНО! СИНТЕЗ KДНК ЗАПУЩЕН!\n"
                "====================================================\n"
                " >>> В «Справочник → Термины» загружены засекреченные данные.\n\n",
                "coding"
            )
            # Добавляем в словарь статьи "Карасин" и "кДНК" (только в память, чтобы не портить учебную базу)
            self.bio_dictionary["карасин"] = {
                "category": "Аномалии Ю.П.К.",
                "definition": (
                    "КАРАСИН [АНОМАЛИИ Ю.П.К.]:\n\n"
                    "Уникальный вольфрамсодержащий металлопротеин-стабилизатор, синтезированный в закрытой лаборатории Ю.П.К. "
                    "Наличие атомов вольфрама в активном центре позволяет вирусным частицам проводить автономные "
                    "окислительно-восстановительные реакции и неограниченно долго жить вне клетки-хозяина.\n\n"
                    "----------------------------------------------------\n"
                    "ИНФОРМАЦИЯ ЗАБЛОКИРОВАНА. ЧТОБЫ ПРОЙТИ ДАЛЬШЕ, ПОДАЙТЕ ЗАЯВКУ НА ПРОПУСК В А.М.Ё.Б.А.:\n"
                    "«Прошу рассмотреть мою кандидатуру в качестве научного сотрудника низшего ранга»"
                )
            }
            self.bio_dictionary["кднк"] = {
                "category": "Аномалии Ю.П.К.",
                "definition": (
                    "KДНК (Карасинизированная Дезоксирибонуклеиновая Кислота):\n\n"
                    "Молекула ДНК, комплексно связанная с вольфрамовым белком Карасином. "
                    "Обладает свойствами автономного хранения, передачи информации и примитивной когнитивной активности."
                )
            }
            self.refresh_term_list()
            showerror("КРИТИЧЕСКАЯ ТРЕВОГА", "НАЙДЕН БЕЛОК КАРАСИН, ОПАСНО! СИНТЕЗ KДНК ЗАПУЩЕН!\n\nПроверьте раздел «Справочник → Термины».")

        self.seq_result.insert(END, f" Найдено кодирующих участков (пептидов): {len(peptides)}\n\n")
        for idx, (aa_list, st_codon) in enumerate(peptides, 1):
            status = f"стоп-кодон {st_codon}" if st_codon else "обрыв цепи (нет стоп-кодона)"
            self.seq_result.insert(END, f" Пептид №{idx} ({len(aa_list)} аминокислот, {status}):\n  ")
            self.seq_result.insert(END, " — ".join(aa_list) if aa_list else "[Пустой пептид]", "coding")
            self.seq_result.insert(END, "\n\n")
            
    def notify_pass_ready(self):
        """Уведомление от А.М.Ё.Б.Ы. о готовности пропуска в лабораторию БИОФАГ"""
        self.ameba_text.config(state=NORMAL)
        self.ameba_text.insert(
            END,
            "\n[БЮРО ПРОПУСКОВ БИОФАГ] А.М.Ё.Б.А.: Проверка завершена! "
            "Ваш временный пропуск одобрен. Заполните данные на бланке.\n\n"
        )
        self.ameba_text.see(END)
        self.ameba_text.config(state=DISABLED)

        # Ставим значок [1] на вкладке, если пользователь сейчас в другом окне
        try:
            if self.notebook.index(self.notebook.select()) != 5:
                self.notebook.tab(5, text="🔬 А.М.Ё.Б.А. [1]")
        except Exception:
            pass

        self.open_lab_pass_window()

    def trigger_horror_gate(self):
        """Маленькое тревожное окно с красной кнопкой перед началом жути"""
        gate = Toplevel(self.root)
        gate.title("СИСТЕМНЫЙ СБОЙ")
        gate.geometry("380x200")
        gate.resizable(False, False)
        gate.transient(self.root)
        gate.grab_set()
        gate.config(bg="#0a0000")

        # Центрируем окно поверх программы
        gate.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() // 2) - 190
        y = self.root.winfo_y() + (self.root.winfo_height() // 2) - 100
        gate.geometry(f"+{x}+{y}")

        lbl_warn = Label(
            gate,
            text="ОБНАРУЖЕН ОБЪЕКТ: HELL-0\n\nВы уверены, что хотите нарушить\nпротокол изоляции?",
            font=("Courier New", 10, "bold"),
            bg="#0a0000",
            fg="#ffcccc",
            justify=CENTER
        )
        lbl_warn.pack(pady=20, padx=15)

        def accept_fate():
            gate.destroy()
            self.start_horror_mode()

        btn_start = Button(
            gate,
            text="НАЧАТЬ ИГРУ",
            font=("Courier New", 12, "bold"),
            bg="#b30000",
            fg="white",
            activebackground="#ff0000",
            activeforeground="white",
            bd=2,
            relief=RAISED,
            cursor="hand2",
            padx=20,
            pady=6,
            command=accept_fate
        )
        btn_start.pack(pady=5)

    def start_horror_mode(self):
        """Запуск жути после нажатия на красную кнопку с полной перекраской ttk-интерфейса"""
        self.horror_active = True
        self.root.title("BioGenio — [ ПРОЕКТ Х.Е.Л.Л.-0 ] // НАРУШЕНИЕ ИЗОЛЯЦИИ")
        
        abyss_black = "#080000"
        blood_dark = "#180000"
        blood_bright = "#ff2a2a"
        blood_dim = "#991111"
        pale_red = "#ffcccc"
        
        self.image_bg = blood_dark
        self.brush_color = blood_bright
        self.root.config(bg=abyss_black)
        self.canvas.config(bg=blood_dark)
        
        # Перекрашиваем все текстовые поля
        widgets = [self.formula_display, self.seq_result, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result, self.tax_display]
        for w in widgets:
            if w is not None:
                w.config(bg=blood_dark, fg=blood_bright, insertbackground=blood_bright)
                
        # Полная перекраска стилей ttk (вкладки, рамки, кнопки, списки)
        self.style.configure("Treeview", background=blood_dark, foreground=pale_red, fieldbackground=blood_dark)
        self.style.map("Treeview", background=[("selected", blood_dim)], foreground=[("selected", "white")])
        
        self.style.configure(".", background=abyss_black, foreground=pale_red, darkcolor=abyss_black, lightcolor=abyss_black, bordercolor=blood_dim)
        self.style.configure("TFrame", background=abyss_black)
        self.style.configure("TPanedwindow", background=abyss_black)
        self.style.configure("TLabel", background=abyss_black, foreground=pale_red)
        self.style.configure("TLabelframe", background=abyss_black, foreground=blood_bright, bordercolor=blood_dim)
        self.style.configure("TLabelframe.Label", background=abyss_black, foreground=blood_bright, font=("Courier New", 10, "bold"))
        
        self.style.configure("TNotebook", background=abyss_black, bordercolor=blood_dim)
        self.style.configure("TNotebook.Tab", background=blood_dark, foreground=pale_red, bordercolor=blood_dim, padding=[8, 4])
        self.style.map("TNotebook.Tab", background=[("selected", abyss_black)], foreground=[("selected", blood_bright)])
        
        for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
            self.style.configure(btn_style, background=blood_dark, foreground=pale_red, bordercolor=blood_bright)
            self.style.map(btn_style, background=[("active", "#330000"), ("pressed", abyss_black)], foreground=[("active", blood_bright)])
            
        self.style.configure("TEntry", fieldbackground=blood_dark, foreground=blood_bright, insertcolor=blood_bright)
        self.style.configure("TCombobox", fieldbackground=blood_dark, foreground=blood_bright, insertcolor=blood_bright)
                # Блокируем все кнопки смены тем в Настройках одной пачкой
        theme_buttons = [
            self.btn_be, self.btn_hacker, self.btn_default,
            self.btn_barotrauma_theme, self.btn_chloroplast_theme,
            self.btn_circulatory_theme, self.btn_copper
        ]
        for btn in theme_buttons:
            btn.config(command=lambda: showerror("ОТКАЗ ДОСТУПА", "Смена темы заблокирована протоколом Х.Е.Л.Л.-0!"))

        # Перекрашиваем кнопку палитры на холсте
        if hasattr(self, "btn_palette"):
            self.btn_palette.config(bg=blood_dark, fg=pale_red, activebackground="#330000", activeforeground=blood_bright)

        # Обновляем цвета Интерактивной доски
        self.update_board_theme_colors(abyss_black, blood_dark, blood_bright, pale_red, blood_bright)
        self.notebook.update()
        
        # Подбрасываем скрытую улику на Интерактивную доску
        self.create_board_element(
            220, 180, "text",
            "ОБЪЕКТ: Х.Е.Л.Л.-0\nСТАТУС: ПРОРЫВ"
        )
        
        # Добавляем таксономию лаборатории Ю.П.К. в дерево Систематики
        self.bio_taxonomy["Х.Е.Л.Л.-0"] = {
            "latin": "Projectum H.E.L.L.-0 (Лаборатория БИОФАГ)",
            "ranks": [
                "Проекты",
                "Генно-созданные",
                "Неклеточные",
                "Синтетические",
                "",
                "",
                "Х.Е.Л.Л.-0"
            ],
            "notes": (
                "СЕКРЕТНЫЙ ОБРАЗЕЦ ЛАБОРАТОРИИ БИОФАГ\n"
                "Статус: Нарушение условий содержания.\n"
                "Сигнатурная последовательность (5'→3'): АТГТГГААГЦГЦТАА\n"
                "Инструкция: Выполните расчёт пептида во вкладке «Генетика → Последовательность»."
            )

        }
        self.bio_tax_groups["Проекты"] = (
            "ЦАРСТВО ПРОЕКТЫ (Архив лаборатории БИОФАГ):\n\n"
            "Закрытая классификация искусственных биологических и квазибиологических структур, "
            "выведенных в стенах лаборатории БИОФАГ\n"
            "Включает два основных отдела: Генно-модифицированные и Генно-созданные."
        )
        self.bio_tax_groups["Генно-созданные"] = (
            "ОТДЕЛ ГЕННО-СОЗДАННЫЕ (Лаборатория БИОФАГ):\n\n"
            "Организмы и структуры, чей геном был синтезирован с нуля без использования природной матрицы.\n"
            "Делится на классы: Клеточные и Неклеточные."
        )
        self.bio_tax_groups["Неклеточные"] = (
            "КЛАСС НЕКЛЕТОЧНЫЕ:\n\n"
            "Синтетические агенты, не имеющие клеточной мембраны и органоидов.\n"
            "Включает порядки: Вирусовидные и Синтетические."
        )
        self.bio_tax_groups["Синтетические"] = (
            "ПОРЯДОК СИНТЕТИЧЕСКИЕ:\n\n"
            "Высшая ступень неклеточных проектов лаборатории БИОФАГ Единственный известный представитель — Х.Е.Л.Л.-0."
        )
        self.refresh_taxonomy_tree()
        
        # Переключаем на Блокнот и запускаем "призрачную печать"
        self.notebook.select(0)
        self.text_area.delete(1.0, END)
        
        ghost_message = (
            "[АРХИВНЫЙ ЛОГ №006 // ПРОЕКТ Х.Е.Л.Л.-0]\n"
            "----------------------------------------------------\n"
            "Если ты видишь этот текст — контур сдерживания прорван.\n"
            "Мы взяли за основу плазмид-эгоситов... и вот что вышло.\n"
            "Спроси у А.М.Ё.Б.Ы. про «Проект Х.Е.Л.Л.-0»...\n"
        )
        
        def type_writer(idx=0):
            if idx < len(ghost_message):
                self.text_area.insert(END, ghost_message[idx])
                self.text_area.see(END)
                self.root.after(random.randint(25, 65), type_writer, idx + 1)
                
        type_writer()
        
    def open_lab_pass_window(self):
        """Окно оформления пропуска (бейджика) в закрытую лабораторию БИОФАГ"""
        if hasattr(self, "pass_win") and self.pass_win.winfo_exists():
            self.pass_win.lift()
            return

        self.pass_win = Toplevel(self.root)
        self.pass_win.title("БЮРО ПРОПУСКОВ // ЛАБОРАТОРИЯ БИОФАГ")
        self.pass_win.geometry("440x360")
        self.pass_win.resizable(False, False)
        self.pass_win.transient(self.root)
        self.pass_win.grab_set()

        is_horror = getattr(self, "horror_active", False)
        bg_main = "#0a0000" if is_horror else "#0d1713"
        bg_card = "#1a0000" if is_horror else "#15261f"
        accent = "#ff2a2a" if is_horror else "#33ff99"
        fg_text = "#ffdddd" if is_horror else "#e2f7eb"

        self.pass_win.config(bg=bg_main)

        # Центрируем окно ровно посередине экрана программы
        self.pass_win.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() // 2) - 220
        y = self.root.winfo_y() + (self.root.winfo_height() // 2) - 180
        self.pass_win.geometry(f"+{x}+{y}")

        Label(
            self.pass_win,
            text="🪪 ВРЕМЕННЫЙ ПРОПУСК В СЕКТОР-6",
            font=("Courier New", 12, "bold"),
            bg=bg_main,
            fg=accent
        ).pack(pady=(14, 2))

        Label(
            self.pass_win,
            text=f"Должность: {self.player_rank}",
            font=("Courier New", 9),
            bg=bg_main,
            fg="#ffd700" if not is_horror else "#ff8888"
        ).pack(pady=(0, 10))

        badge_card = Frame(self.pass_win, bg=bg_card, highlightbackground=accent, highlightthickness=2, padx=18, pady=15)
        badge_card.pack(fill=BOTH, expand=True, padx=20, pady=4)

        Label(badge_card, text="Имя сотрудника:", font=("Courier New", 10, "bold"), bg=bg_card, fg=fg_text).pack(anchor=W)
        name_ent = Entry(badge_card, font=("Courier New", 12), bg=bg_main, fg=fg_text, insertbackground=accent)
        name_ent.pack(fill=X, pady=(4, 14))
        name_ent.focus_set()

        Label(badge_card, text="Пол:", font=("Courier New", 10, "bold"), bg=bg_card, fg=fg_text).pack(anchor=W, pady=(0, 6))

        selected_gender = StringVar(value="М")
        gender_btns = {}

        def select_gender(g_val):
            selected_gender.set(g_val)
            for key, btn in gender_btns.items():
                if key == g_val:
                    btn.config(bg=accent, fg=bg_main, relief=SUNKEN)
                else:
                    btn.config(bg=bg_main, fg=fg_text, relief=RAISED)

        g_row = Frame(badge_card, bg=bg_card)
        g_row.pack(fill=X, pady=(0, 10))

        for g_opt in ["М", "Ж", "Плинтус"]:
            b = Button(
                g_row,
                text=g_opt,
                font=("Courier New", 10, "bold"),
                bg=bg_main,
                fg=fg_text,
                bd=1,
                cursor="hand2",
                padx=14,
                pady=4,
                command=lambda val=g_opt: select_gender(val)
            )
            b.pack(side=LEFT, expand=True, fill=X, padx=4)
            gender_btns[g_opt] = b

        select_gender("М")

        def confirm_badge():
            entered_name = name_ent.get().strip()
            if not entered_name:
                showerror("Ошибка заполнения", "Укажите имя в пропуске!", parent=self.pass_win)
                return
            self.player_name = entered_name
            self.player_gender = selected_gender.get()
            self.pass_win.destroy()

            showinfo(
                "ДОПУСК ПОДТВЕРЖДЁН",
                f"Бейджик зарегистрирован:\n"
                f"Сотрудник: {self.player_name}\n"
                f"Пол: {self.player_gender}\n"
                f"Ранг: {self.player_rank}\n\n"
                f"Шлюз в лабораторию БИОФАГ открыт."
            )
            # Сюда следующим этапом подключим запуск самой визуальной новеллы:
            HellVisualNovel(self)


        Button(
            self.pass_win,
            text="✅ ВЫДАТЬ БЕЙДЖИК И ВОЙТИ",
            font=("Courier New", 11, "bold"),
            bg="#b30000" if is_horror else "#1f7a4c",
            fg="white",
            activebackground=accent,
            activeforeground="white",
            bd=1,
            relief=RAISED,
            cursor="hand2",
            pady=8,
            command=confirm_badge
        ).pack(fill=X, padx=20, pady=14)

    def create_dictionary_tab(self):
        self.dict_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.dict_frame, text="📚 Справочник")
        
        ref_notebook = ttk.Notebook(self.dict_frame)
        ref_notebook.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # ================= ПОДВКЛАДКА 1: ТЕРМИНЫ =================
        terms_tab = ttk.Frame(ref_notebook)
        ref_notebook.add(terms_tab, text="Термины")
        
        self.main_paned = ttk.PanedWindow(terms_tab, orient=VERTICAL)
        self.main_paned.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        self.dict_top_bar = ttk.Frame(self.main_paned)
        self.main_paned.add(self.dict_top_bar, weight=0)
        
        ttk.Label(self.dict_top_bar, text="🔍 Быстрый поиск:").pack(side=LEFT, padx=(5, 2))
        self.search_ent = ttk.Entry(self.dict_top_bar, width=25)
        self.search_ent.pack(side=LEFT, padx=2)
        self.search_ent.bind("<KeyRelease>", lambda e: self.filter_list_by_search())
        
        ttk.Button(self.dict_top_bar, text="➕ Добавить термин", command=self.add_term_popup, style="Gray.TButton").pack(side=RIGHT, padx=5)
        ttk.Button(self.dict_top_bar, text="❌ Удалить термин", command=self.delete_selected_term, style="Gray.TButton").pack(side=RIGHT, padx=5)
        
        self.content_paned = ttk.PanedWindow(self.main_paned, orient=HORIZONTAL)
        self.main_paned.add(self.content_paned, weight=1)
        
        self.list_frame = ttk.LabelFrame(self.content_paned, text="Категории и термины")
        self.content_paned.add(self.list_frame, weight=1)
        
        list_scroll = ttk.Scrollbar(self.list_frame)
        list_scroll.pack(side=RIGHT, fill=Y)
        
        self.terms_tree = ttk.Treeview(self.list_frame, show="tree", yscrollcommand=list_scroll.set, selectmode="browse")
        self.terms_tree.pack(fill=BOTH, expand=True, padx=2, pady=2)
        list_scroll.config(command=self.terms_tree.yview)
        self.terms_tree.bind("<<TreeviewSelect>>", self.on_term_selected)
        
        self.display_frame = ttk.LabelFrame(self.content_paned, text="Определение")
        self.content_paned.add(self.display_frame, weight=2)
        
        display_scroll = ttk.Scrollbar(self.display_frame)
        display_scroll.pack(side=RIGHT, fill=Y)
        
        self.dict_display = Text(self.display_frame, font=("Arial", 16), wrap=WORD, yscrollcommand=display_scroll.set)
        self.dict_display.pack(fill=BOTH, expand=True, padx=2, pady=2)
        display_scroll.config(command=self.dict_display.yview)
        
        # ================= ПОДВКЛАДКА 2: СИСТЕМАТИКА =================
        tax_tab = ttk.Frame(ref_notebook)
        ref_notebook.add(tax_tab, text="🌿 Систематика")
        
        self.load_taxonomy()
        
        tax_top = ttk.Frame(tax_tab)
        tax_top.pack(fill=X, padx=5, pady=5)
        
        ttk.Button(tax_top, text="➕ Добавить организм", command=self.add_taxon_popup, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="✏️ Описание таксона", command=self.edit_taxon_note_popup, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="⚖️ Сравнить 2 вида", command=self.compare_taxa_popup, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="📌 На доску", command=self.send_taxon_to_board, style="Orange.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="❌ Удалить", command=self.delete_selected_taxon, style="Gray.TButton").pack(side=RIGHT, padx=3)
        
        tax_paned = ttk.PanedWindow(tax_tab, orient=HORIZONTAL)
        tax_paned.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        tax_left = ttk.LabelFrame(tax_paned, text="Дерево таксонов")
        tax_paned.add(tax_left, weight=1)
        
        tax_scroll = ttk.Scrollbar(tax_left)
        tax_scroll.pack(side=RIGHT, fill=Y)
        
        self.tax_tree = ttk.Treeview(tax_left, show="tree", yscrollcommand=tax_scroll.set, selectmode="browse")
        self.tax_tree.pack(fill=BOTH, expand=True, padx=2, pady=2)
        tax_scroll.config(command=self.tax_tree.yview)
        self.tax_tree.bind("<<TreeviewSelect>>", self.on_taxon_selected)
        
        tax_right = ttk.LabelFrame(tax_paned, text="Таксономический паспорт")
        tax_paned.add(tax_right, weight=2)
        
        self.tax_display = Text(tax_right, font=("Courier New", 15), wrap=WORD)
        self.tax_display.pack(fill=BOTH, expand=True, padx=2, pady=2)
        
        # ================= ПОДВКЛАДКА 3: ФОРМУЛЫ =================
        formulas_tab = ttk.Frame(ref_notebook)
        ref_notebook.add(formulas_tab, text="🧪 Формулы")

        self.load_formulas()

        f_top = ttk.Frame(formulas_tab)
        f_top.pack(fill=X, padx=5, pady=5)

        ttk.Label(f_top, text="🔍 Поиск формулы:").pack(side=LEFT, padx=(5, 2))
        self.formula_search_ent = ttk.Entry(f_top, width=25)
        self.formula_search_ent.pack(side=LEFT, padx=2)
        self.formula_search_ent.bind("<KeyRelease>", lambda e: self.refresh_formula_list())

        ttk.Button(f_top, text="➕ Добавить формулу", command=self.add_formula_popup, style="Mint.TButton").pack(side=RIGHT, padx=3)
        ttk.Button(f_top, text="❌ Удалить", command=self.delete_selected_formula, style="Gray.TButton").pack(side=RIGHT, padx=3)
        ttk.Button(f_top, text="📝 В Блокнот", command=self.send_formula_to_notepad, style="Orange.TButton").pack(side=RIGHT, padx=3)

        f_paned = ttk.PanedWindow(formulas_tab, orient=HORIZONTAL)
        f_paned.pack(fill=BOTH, expand=True, padx=5, pady=5)

        f_left = ttk.LabelFrame(f_paned, text="Разделы и формулы")
        f_paned.add(f_left, weight=1)

        f_scroll = ttk.Scrollbar(f_left)
        f_scroll.pack(side=RIGHT, fill=Y)

        self.formulas_tree = ttk.Treeview(f_left, show="tree", yscrollcommand=f_scroll.set, selectmode="browse")
        self.formulas_tree.pack(fill=BOTH, expand=True, padx=2, pady=2)
        f_scroll.config(command=self.formulas_tree.yview)
        self.formulas_tree.bind("<<TreeviewSelect>>", self.on_formula_selected)

        f_right = ttk.LabelFrame(f_paned, text="Карточка формулы и расшифровка")
        f_paned.add(f_right, weight=2)

        self.formula_display = Text(f_right, font=("Courier New", 15), wrap=WORD)
        self.formula_display.pack(fill=BOTH, expand=True, padx=2, pady=2)

        self.root.after(140, self.refresh_formula_list)

        self.root.after(100, self.refresh_term_list)
        self.root.after(120, self.refresh_taxonomy_tree)

    def load_taxonomy(self):
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        self.tax_filename = os.path.join(base_dir, "bio_taxonomy.json")
        default_species = {
            "Волк обыкновенный": {
                "latin": "Canis lupus",
                "ranks": ["Животные", "Хордовые", "Млекопитающие", "Хищные", "Псовые", "Волки", "Волк обыкновенный"],
                "notes": "Типичный представитель плацентарных хищников. Зубная формула: I 3/3, C 1/1, P 4/4, M 2/3."
            },
            "Ланцетник европейский": {
                "latin": "Branchiostoma lanceolatum",
                "ranks": ["Животные", "Хордовые", "Бесчерепные", "Ланцетникообразные", "Ланцетниковые", "Ланцетники", "Ланцетник европейский"],
                "notes": "Хорда сохраняется всю жизнь. Головной мозг отсутствует, выделительная система — нефридии."
            }
        }
        default_groups = {
            "Хордовые": "ТИП ХОРДОВЫЕ (Chordata):\n\nАроморфозы:\n1) Внутренний осевой скелет — хорда.\n2) Нервная трубка на спинной стороне тела.\n3) Жаберные щели в глотке.\n4) Замкнутая кровеносная система и сердце на брюшной стороне.",
            "Млекопитающие": "КЛАСС МЛЕКОПИТАЮЩИЕ (Mammalia):\n\nАроморфозы:\n1) Вскармливание детенышей молоком.\n2) Волосяной покров и теплокровность.\n3) Четырехкамерное сердце (полное разделение кругов кровообращения).\n4) Альвеолярные легкие и диафрагма."
        }
        try:
            if os.path.exists(self.tax_filename) and os.path.getsize(self.tax_filename) > 0:
                with open(self.tax_filename, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    # Поддержка нового формата с разделением на species и groups
                    if "species" in data and "groups" in data:
                        self.bio_taxonomy = data["species"]
                        self.bio_tax_groups = data["groups"]
                    else:
                        # Миграция старого формата, если файл уже был создан
                        self.bio_taxonomy = data
                        self.bio_tax_groups = default_groups
                        self.save_taxonomy()
                    return
        except Exception:
            pass
        self.bio_taxonomy = default_species
        self.bio_tax_groups = default_groups
        self.save_taxonomy()

    def save_taxonomy(self):
        try:
            payload = {
                "species": self.bio_taxonomy,
                "groups": self.bio_tax_groups
            }
            with open(self.tax_filename, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=4)
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить систематику: {e}")
            
    def send_taxon_to_board(self):
        content = self.tax_display.get(1.0, END).strip()
        if not content:
            showerror("Внимание", "Сначала выберите конкретный вид или таксон в дереве систематики!")
            return
        self.create_board_element(150, 150, "text", content)
        self.notebook.select(0)
        showinfo("Готово", "Карточка таксона добавлена на интерактивную доску!")

    def compare_taxa_popup(self):
        species_list = sorted(self.bio_taxonomy.keys())
        if len(species_list) < 2:
            showerror("Ошибка", "В базе должно быть минимум 2 организма для сравнения!")
            return
            
        popup = Toplevel(self.root)
        popup.title("Сравнение таксонов")
        popup.geometry("420x230")
        popup.resizable(False, False)
        popup.transient(self.root)
        popup.grab_set()
        
        ttk.Label(popup, text="Организм 1:").pack(anchor=W, padx=15, pady=(10, 2))
        cb1 = ttk.Combobox(popup, values=species_list, state="readonly")
        cb1.current(0)
        cb1.pack(fill=X, padx=15)
        
        ttk.Label(popup, text="Организм 2:").pack(anchor=W, padx=15, pady=(10, 2))
        cb2 = ttk.Combobox(popup, values=species_list, state="readonly")
        cb2.current(1)
        cb2.pack(fill=X, padx=15)
        
        def run_compare():
            s1, s2 = cb1.get(), cb2.get()
            r1 = self.bio_taxonomy[s1].get("ranks", [])
            r2 = self.bio_taxonomy[s2].get("ranks", [])
            labels = ["Царство", "Тип / Отдел", "Класс", "Отряд / Порядок", "Семейство", "Род", "Вид"]
            
            common_rank = "Нет общих таксонов"
            for lbl, val1, val2 in zip(labels, r1, r2):
                if val1.strip().lower() == val2.strip().lower():
                    common_rank = f"{lbl} — {val1}"
                else:
                    break
                    
            self.tax_display.delete(1.0, END)
            self.tax_display.insert(END, "=== СРАВНЕНИЕ ВИДОВ ===\n\n")
            self.tax_display.insert(END, f"1) {s1} ({self.bio_taxonomy[s1].get('latin', '')})\n")
            self.tax_display.insert(END, f"2) {s2} ({self.bio_taxonomy[s2].get('latin', '')})\n\n")
            self.tax_display.insert(END, f"🎯 Ближайший общий таксон:\n   {common_rank}\n")
            popup.destroy()
            
        ttk.Button(popup, text="Найти общий таксон", command=run_compare, style="Mint.TButton").pack(pady=15)

    def add_taxon_popup(self):
        popup = Toplevel(self.root)
        popup.title("Добавить организм в систематику")
        popup.geometry("420x480")
        popup.transient(self.root)
        popup.grab_set()
        
        fields = ["Царство", "Тип / Отдел", "Класс", "Отряд / Порядок", "Семейство", "Род", "Вид (Русское название)", "Латинское название"]
        entries = {}
        
        for f_name in fields:
            row = ttk.Frame(popup)
            row.pack(fill=X, padx=10, pady=2)
            ttk.Label(row, text=f"{f_name}:", width=22).pack(side=LEFT)
            ent = ttk.Entry(row)
            ent.pack(side=RIGHT, fill=X, expand=True)
            entries[f_name] = ent
            
        ttk.Label(popup, text="Особенности / Ароморфозы:").pack(anchor=W, padx=10, pady=(5, 0))
        notes_txt = Text(popup, height=4, wrap=WORD)
        notes_txt.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        def save_taxon():
            species = entries["Вид (Русское название)"].get().strip()
            if not species:
                showerror("Ошибка", "Укажите название вида!")
                return
            ranks = [
                entries["Царство"].get().strip() or "Не указано",
                entries["Тип / Отдел"].get().strip() or "Не указано",
                entries["Класс"].get().strip() or "Не указано",
                entries["Отряд / Порядок"].get().strip() or "Не указано",
                entries["Семейство"].get().strip() or "Не указано",
                entries["Род"].get().strip() or "Не указано",
                species
            ]
            self.bio_taxonomy[species] = {
                "latin": entries["Латинское название"].get().strip(),
                "ranks": ranks,
                "notes": notes_txt.get(1.0, END).strip()
            }
            self.save_taxonomy()
            self.refresh_taxonomy_tree()
            popup.destroy()
            
        ttk.Button(popup, text="Сохранить в базу", command=save_taxon, style="Mint.TButton").pack(pady=10)

    def refresh_taxonomy_tree(self):
        for item in self.tax_tree.get_children():
            self.tax_tree.delete(item)
            
        rank_prefixes = ["Царство", "Тип/Отдел", "Класс", "Отряд/Порядок", "Семейство", "Род", "Вид"]
        nodes = {}
        
        for species_name, info in sorted(self.bio_taxonomy.items()):
            ranks = info.get("ranks", [])
            parent_id = ""
            path = []
            for idx, rank_val in enumerate(ranks):
                if not rank_val.strip():
                    continue
                path.append(rank_val.lower())
                key = tuple(path)
                if key not in nodes:
                    prefix = rank_prefixes[idx] if idx < len(rank_prefixes) else "Таксон"
                    is_leaf = (idx == len(ranks) - 1)
                    # В values передаем тип узла ("species" или "group"), его имя и ранг
                    if is_leaf:
                        vals = ("species", species_name, prefix)
                    else:
                        vals = ("group", rank_val, prefix)
                    nodes[key] = self.tax_tree.insert(parent_id, END, text=f"{prefix}: {rank_val}", open=True, values=vals)
                parent_id = nodes[key]

    def on_taxon_selected(self, event):
        sel = self.tax_tree.selection()
        if not sel:
            return
        vals = self.tax_tree.item(sel[0], "values")
        self.tax_display.delete(1.0, END)
        if not vals or len(vals) < 3:
            return
            
        node_type, name, rank_label = vals[0], vals[1], vals[2]
        if node_type == "species" and name in self.bio_taxonomy:
            info = self.bio_taxonomy[name]
            ranks = info.get("ranks", [])
            labels = ["Царство", "Тип / Отдел", "Класс", "Отряд / Порядок", "Семейство", "Род", "Вид"]
            
            text = f"=== {name.upper()} ({info.get('latin', 'без лат. назв.')}) ===\n\n"
            for lbl, val in zip(labels, ranks):
                text += f"  {lbl:<16}: {val}\n"
            text += f"\n--- ХАРАКТЕРИСТИКА ВИДА ---\n{info.get('notes', 'Описание пока не добавлено.')}"
            self.tax_display.insert(END, text)
            
        elif node_type == "group":
            desc = self.bio_tax_groups.get(name, "Определение для этого таксона пока не задано.\nНажмите «✏️ Описание таксона» выше, чтобы добавить характеристику или ароморфозы.")
            
            # Находим все виды из базы, которые входят в эту группу
            members = [sp for sp, inf in self.bio_taxonomy.items() if name in inf.get("ranks", [])]
            members_str = ", ".join(sorted(members)) if members else "нет"
            
            text = f"=== ТАКСОН: {rank_label.upper()} «{name.upper()}» ===\n\n"
            text += f"{desc}\n\n"
            text += f"--- ПРЕДСТАВИТЕЛИ В БАЗЕ ({len(members)}) ---\n{members_str}"
            self.tax_display.insert(END, text)

    def edit_taxon_note_popup(self):
        sel = self.tax_tree.selection()
        if not sel:
            showerror("Внимание", "Сначала выберите любой таксон (группу или вид) в дереве слева!")
            return
        vals = self.tax_tree.item(sel[0], "values")
        if not vals or len(vals) < 3:
            return
            
        node_type, name, rank_label = vals[0], vals[1], vals[2]
        popup = Toplevel(self.root)
        popup.title(f"Определение: {name}")
        popup.geometry("450x510")
        popup.transient(self.root)
        popup.grab_set()
        
        ttk.Label(popup, text=f"Характеристика / ароморфозы ({rank_label}: {name}):", font=("Arial", 10, "bold")).pack(anchor=W, padx=10, pady=(10, 5))
        
        txt = Text(popup, wrap=WORD, font=("Arial", 11))
        txt.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        # Загружаем текущий текст, если он уже есть
        if node_type == "species" and name in self.bio_taxonomy:
            txt.insert(END, self.bio_taxonomy[name].get("notes", ""))
        elif node_type == "group":
            txt.insert(END, self.bio_tax_groups.get(name, ""))
            
        def save_note():
            new_text = txt.get(1.0, END).strip()
            if node_type == "species" and name in self.bio_taxonomy:
                self.bio_taxonomy[name]["notes"] = new_text
            elif node_type == "group":
                self.bio_tax_groups[name] = new_text
            self.save_taxonomy()
            self.on_taxon_selected(None)  # Сразу обновляем экран просмотра
            popup.destroy()
            
        ttk.Button(popup, text="💾 Сохранить описание", command=save_note, style="Mint.TButton").pack(pady=10)

    def delete_selected_taxon(self):
        sel = self.tax_tree.selection()
        if not sel:
            return
        vals = self.tax_tree.item(sel[0], "values")
        if not vals or vals[0] != "species":
            showerror("Ошибка", "Удалять можно только конкретный вид в самом низу ветки!")
            return
        species = vals[1]

        if askyesno("Удаление", f"Удалить '{species}' из систематики?"):
            del self.bio_taxonomy[species]
            self.tax_display.delete(1.0, END)
            self.save_taxonomy()
            self.refresh_taxonomy_tree()

    def refresh_term_list(self):
        for item in self.terms_tree.get_children(): 
            self.terms_tree.delete(item)
            
        folder_nodes = {}  # Кэш созданных веток: кортеж пути -> ID узла в Treeview
        
        # Сортируем все слова, чтобы дерево выстраивалось по алфавиту
        for word in sorted(self.bio_dictionary.keys()):
            info = self.bio_dictionary[word]
            raw_cat = info.get("category", "Общее") if isinstance(info, dict) else "Общее"
            
            # Разбиваем путь по "/" или "\", убираем лишние пробелы
            parts = [p.strip() for p in raw_cat.replace("\\", "/").split("/") if p.strip()]
            if not parts:
                parts = ["Общее"]
                
            parent_id = ""
            current_path = []
            
            for idx, part in enumerate(parts):
                current_path.append(part.lower())
                path_key = tuple(current_path)
                
                if path_key not in folder_nodes:
                    # Главную корневую категорию пишем ЗАГЛАВНЫМИ, подгруппы — с заглавной буквы
                    label = part.upper() if idx == 0 else part.capitalize()
                    node_id = self.terms_tree.insert(parent_id, END, text=label, open=True)
                    folder_nodes[path_key] = node_id
                    
                parent_id = folder_nodes[path_key]
                
            # Добавляем сам термин в самую глубокую папку
            self.terms_tree.insert(parent_id, END, text=word.capitalize(), values=(word,))

    def filter_list_by_search(self):
        search_query = self.search_ent.get().strip().lower()
        if not search_query:
            self.refresh_term_list()
            return
            
        for item in self.terms_tree.get_children(): 
            self.terms_tree.delete(item)
            
        for word, info in self.bio_dictionary.items():
            if word.lower().startswith(search_query):
                cat = (info.get("category", "Общее") if isinstance(info, dict) else "Общее").strip().capitalize().upper()
                self.terms_tree.insert("", END, text=f"{word.capitalize()} ({cat})", values=(word,))
                
    def add_term_popup(self):
        popup = Toplevel(self.root)
        popup.title("Добавить термин")
        popup.geometry("400x320")
        popup.transient(self.root)
        popup.grab_set()
        
        ttk.Label(popup, text="Категория (можно через /, напр. Зоология/Членистоногие):").pack(anchor=W, padx=10, pady=2)
        cat_ent = ttk.Entry(popup, width=40)
        cat_ent.pack(fill=X, padx=10)
        cat_ent.insert(0, "Общее")
        
        ttk.Label(popup, text="Слово:").pack(anchor=W, padx=10, pady=2)
        word_ent = ttk.Entry(popup, width=40)
        word_ent.pack(fill=X, padx=10)
        
        ttk.Label(popup, text="Значение:").pack(anchor=W, padx=10, pady=2)
        desc_txt = Text(popup, height=5, wrap=WORD)
        desc_txt.pack(fill=BOTH, expand=True, padx=10, pady=2)
        
        def save_new_word():
            c = cat_ent.get().strip() or "Общее"
            w = word_ent.get().strip().lower()
            d = desc_txt.get(1.0, END).strip()
            if w and d:
                self.bio_dictionary[w] = {
                    "category": c,
                    "definition": f"{w.upper()} [{c.upper()}]:\n\n{d}"
                }
                popup.destroy()
                self.save_dictionary()
                self.refresh_term_list()
                
        ttk.Button(popup, text="Сохранить", command=save_new_word).pack(pady=10)

    def on_term_selected(self, event):
        sel = self.terms_tree.selection()
        if not sel: 
            return
        vals = self.terms_tree.item(sel[0], "values")
        self.dict_display.delete(1.0, END)
        
        if vals and vals[0] in self.bio_dictionary:
            info = self.bio_dictionary[vals[0]]
            definition = info.get("definition", info) if isinstance(info, dict) else info
            self.dict_display.insert(END, definition)

    def delete_selected_term(self):
        sel = self.terms_tree.selection()
        if not sel or not self.terms_tree.item(sel[0], "values"):
            showerror("Ошибка", "Выберите конкретный термин внутри категории!")
            return
        word = self.terms_tree.item(sel[0], "values")[0]
        from tkinter.messagebox import askyesno
        if askyesno("Подтверждение", f"Удалить термин '{word.capitalize()}'?"):
            del self.bio_dictionary[word]
            self.dict_display.delete(1.0, END); self.save_dictionary(); self.refresh_term_list()
            
    def load_formulas(self):
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        self.formulas_file = os.path.join(base_dir, "bio_formulas.json")
        default_formulas = {
            "Длина гена (ДНК)": {
                "category": "Молекулярная биология",
                "formula": "L(ДНК) = N(нукл. 1 цепи) × 0,34 нм",
                "desc": "Расстояние между соседними нуклеотидами в спирали ДНК составляет 0,34 нм (3,4 Å). Для расчёта берётся число нуклеотидов только ОДНОЙ цепи!"
            },
            "Число типов гамет": {
                "category": "Генетика",
                "formula": "N = 2ⁿ",
                "desc": "Где n — количество гетерозиготных пар аллелей (например, для АаBbCc n = 3, число типов гамет = 2³ = 8) при независимом наследовании."
            },
            "Правило Линдемана (10%)": {
                "category": "Экология",
                "formula": "E(n) = E(1) × 0,1⁽ⁿ⁻¹⁾",
                "desc": "На каждый следующий трофический уровень экологической пирамиды переходит в среднем около 10% энергии (или биомассы) предыдущего уровня."
            }
        }
        try:
            if os.path.exists(self.formulas_file) and os.path.getsize(self.formulas_file) > 0:
                with open(self.formulas_file, "r", encoding="utf-8") as f:
                    self.bio_formulas = json.load(f)
                return
        except Exception:
            pass
        self.bio_formulas = default_formulas
        self.save_formulas()

    def save_formulas(self):
        try:
            with open(self.formulas_file, "w", encoding="utf-8") as f:
                json.dump(self.bio_formulas, f, ensure_ascii=False, indent=4)
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить формулы: {e}")

    def refresh_formula_list(self):
        for item in self.formulas_tree.get_children():
            self.formulas_tree.delete(item)
        q = self.formula_search_ent.get().strip().lower() if hasattr(self, "formula_search_ent") else ""
        folders = {}
        for name in sorted(self.bio_formulas.keys()):
            if q and q not in name.lower():
                continue
            info = self.bio_formulas[name]
            cat = info.get("category", "Общие формулы").strip()
            if cat not in folders:
                folders[cat] = self.formulas_tree.insert("", END, text=cat.upper(), open=True)
            self.formulas_tree.insert(folders[cat], END, text=name, values=(name,))

    def on_formula_selected(self, event):
        sel = self.formulas_tree.selection()
        if not sel:
            return
        vals = self.formulas_tree.item(sel[0], "values")
        self.formula_display.delete(1.0, END)
        if vals and vals[0] in self.bio_formulas:
            name = vals[0]
            info = self.bio_formulas[name]
            text = (
                f"=== {name.upper()} ===\n"
                f"Раздел: {info.get('category', 'Общее')}\n\n"
                f"ФОРМУЛА:\n{info.get('formula', '')}\n\n"
                f"ПОЯСНЕНИЕ И ОБОЗНАЧЕНИЯ:\n{info.get('desc', '')}"
            )
            self.formula_display.insert(END, text)

    def add_formula_popup(self):
        popup = Toplevel(self.root)
        popup.title("Добавить формулу")
        popup.geometry("430x360")
        popup.transient(self.root)
        popup.grab_set()

        ttk.Label(popup, text="Раздел (например, Биохимия):").pack(anchor=W, padx=10, pady=(8, 2))
        cat_ent = ttk.Entry(popup)
        cat_ent.pack(fill=X, padx=10)
        cat_ent.insert(0, "Молекулярная биология")

        ttk.Label(popup, text="Название формулы:").pack(anchor=W, padx=10, pady=(6, 2))
        name_ent = ttk.Entry(popup)
        name_ent.pack(fill=X, padx=10)

        ttk.Label(popup, text="Запись формулы:").pack(anchor=W, padx=10, pady=(6, 2))
        form_ent = ttk.Entry(popup, font=("Courier New", 11))
        form_ent.pack(fill=X, padx=10)

        ttk.Label(popup, text="Пояснение величин:").pack(anchor=W, padx=10, pady=(6, 2))
        desc_txt = Text(popup, height=5, wrap=WORD)
        desc_txt.pack(fill=BOTH, expand=True, padx=10, pady=4)

        def save_new_formula():
            n = name_ent.get().strip()
            f_str = form_ent.get().strip()
            if not n or not f_str:
                showerror("Ошибка", "Укажите название и саму формулу!")
                return
            self.bio_formulas[n] = {
                "category": cat_ent.get().strip() or "Общие формулы",
                "formula": f_str,
                "desc": desc_txt.get(1.0, END).strip()
            }
            self.save_formulas()
            self.refresh_formula_list()
            popup.destroy()

        ttk.Button(popup, text="💾 Сохранить формулу", command=save_new_formula, style="Mint.TButton").pack(pady=8)

    def delete_selected_formula(self):
        sel = self.formulas_tree.selection()
        if not sel or not self.formulas_tree.item(sel[0], "values"):
            showerror("Ошибка", "Выберите конкретную формулу внутри раздела!")
            return
        name = self.formulas_tree.item(sel[0], "values")[0]
        if askyesno("Удаление", f"Удалить формулу «{name}»?"):
            del self.bio_formulas[name]
            self.formula_display.delete(1.0, END)
            self.save_formulas()
            self.refresh_formula_list()

    def send_formula_to_notepad(self):
        content = self.formula_display.get(1.0, END).strip()
        if not content:
            showerror("Внимание", "Сначала выберите формулу из списка!")
            return
        self.text_area.insert(END, f"\n{content}\n")
        self.notebook.select(0)
        showinfo("BioGenio", "Формула добавлена в Блокнот!")
     
    def save_board_state(self):
        """Сериализация элементов доски и их связей в файл схемы JSON"""
        filepath = asksaveasfilename(defaultextension=".json", filetypes=[("JSON схемы", "*.json"), ("Все файлы", "*.*")])
        if not filepath: return
        
        serializable_elements = {}
        for tag, info in self.board_elements.items():
            serializable_elements[tag] = {
                "type": info["type"], "data": info["data"], "x": info["x"], "y": info["y"]
            }
        
        serializable_connections = [(c[0], c[1]) for c in self.board_connections]
        payload = {"elements": serializable_elements, "connections": serializable_connections}
        
        try:
            with open(filepath, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=4)
            showinfo("Успех", "Состояние доски успешно сохранено!")
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить доску: {e}")
    
    def load_board_state(self):
        """Восстановление структуры доски и связей из JSON файла"""
        filepath = askopenfilename(filetypes=[("JSON схемы", "*.json"), ("Все файлы", "*.*")])
        if not filepath: return
        
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                payload = json.load(f)
            
            self.board_canvas.delete("all")
            self.board_elements.clear()
            self.board_connections.clear()
            self.board_objects.clear()
            self.linking_source = None
            
            # Сначала генерируем все сохраненные карточки
            for tag, info in payload.get("elements", {}).items():
                self.create_board_element(info["x"], info["y"], info["type"], info["data"], force_id=tag)
            
            # На основе восстановленных ID прокладываем соединительные стрелки
            for (id_from, id_to) in payload.get("connections", []):
                if id_from in self.board_elements and id_to in self.board_elements:
                    x1, y1 = self.board_elements[id_from]["x"], self.board_elements[id_from]["y"]
                    x2, y2 = self.board_elements[id_to]["x"], self.board_elements[id_to]["y"]
                    line_id = self.board_canvas.create_line(
                        x1, y1, x2, y2, fill=self.line_color, width=2, arrow=LAST, tags="board_line"
                    )
                    self.board_canvas.tag_lower(line_id)
                    self.board_connections.append((id_from, id_to, line_id))
                    
            showinfo("Успех", "Интерактивная доска успешно загружена!")
        except Exception as e:
            showerror("Ошибка", f"Не удалось восстановить данные: {e}")
            
    def show_testers_window(self):
        """Окно со списком тестировщиков BioGenio Prototype-X"""
        t_win = Toplevel(self.root)
        t_win.title("Тестировщики — BioGenio Prototype")
        t_win.geometry("500x400")
        t_win.resizable(False, False)
        t_win.transient(self.root)
        t_win.grab_set()

        is_horror = getattr(self, "horror_active", False)
        bg_main = "#080000" if is_horror else "#0c1410"
        bg_card = "#1a0000" if is_horror else "#13221b"
        accent = "#ff1a1a" if is_horror else "#33ff99"
        fg_text = "#ffcccc" if is_horror else "#d8f8e8"

        t_win.config(bg=bg_main)

        t_win.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() // 2) - 250
        y = self.root.winfo_y() + (self.root.winfo_height() // 2) - 200
        t_win.geometry(f"+{x}+{y}")

        Label(
            t_win,
            text="🧪 ПОЧЁТНЫЙ РЕЕСТР ТЕСТИРОВЩИКОВ",
            font=("Courier New", 13, "bold"),
            bg=bg_main,
            fg=accent
        ).pack(pady=(15, 2))

        Label(
            t_win,
            text="Испытатели лабораторных прототипов BioGenio",
            font=("Courier New", 9),
            bg=bg_main,
            fg=fg_text
        ).pack(pady=(0, 12))

        card = Frame(t_win, bg=bg_card, highlightbackground=accent, highlightthickness=1, padx=16, pady=14)
        card.pack(fill=BOTH, expand=True, padx=20, pady=5)

        testers_text = (
            "[ ИСПЫТАТЕЛИ СБОРКИ BIOGENIO-PROTOTYPE ]\n\n"
            "  • Вьетнамская креветка \n"
            "    (Главный критик чистоты научного инструмента)\n\n"
            "  • Yura_X\n"
            "    (Полевой тест HELL-0\n"
            "     и директорские проверки допуска)\n"
        )

        Label(
            card,
            text=testers_text,
            font=("Courier New", 10, "bold"),
            bg=bg_card,
            fg=fg_text,
            justify=LEFT,
            anchor="nw"
        ).pack(fill=BOTH, expand=True)

        Button(
            t_win,
            text="ЗАКРЫТЬ",
            font=("Courier New", 9, "bold"),
            bg=bg_card,
            fg=accent,
            activebackground=accent,
            activeforeground=bg_main,
            bd=1,
            relief=SOLID,
            cursor="hand2",
            padx=18,
            pady=5,
            command=t_win.destroy
        ).pack(pady=14)

    def show_about_window(self):
        """Окно паспорта программы 'О программе'"""
        about_win = Toplevel(self.root)
        about_win.title("О программе — BioGenio Prototype-X")
        about_win.geometry("520x480")
        about_win.resizable(False, False)
        about_win.transient(self.root)
        about_win.grab_set()

        # Подстраиваем цвета окна под текущую тему (обычную или хоррор-режим)
        is_horror = getattr(self, "horror_active", False)
        bg_main = "#080000" if is_horror else "#0c1410"
        bg_card = "#1a0000" if is_horror else "#13221b"
        accent = "#ff1a1a" if is_horror else "#33ff99"
        fg_text = "#ffcccc" if is_horror else "#d8f8e8"

        about_win.config(bg=bg_main)

        # Центрируем окно поверх главного экрана
        about_win.update_idletasks()
        x = self.root.winfo_x() + (self.root.winfo_width() // 2) - 260
        y = self.root.winfo_y() + (self.root.winfo_height() // 2) - 235
        about_win.geometry(f"+{x}+{y}")

        # Шапка паспорта сборки
        Label(
            about_win,
            text="🧬 BIOGENIO // PROTOTYPE-X",
            font=("Courier New", 14, "bold"),
            bg=bg_main,
            fg=accent
        ).pack(pady=(15, 2))

        Label(
            about_win,
            text="Рабочее место гениев • Ядро А.М.Ё.Б.А. v3.0",
            font=("Courier New", 9),
            bg=bg_main,
            fg=fg_text
        ).pack(pady=(0, 12))

        # Блок информации (Карточка досье)
        info_frame = Frame(about_win, bg=bg_card, highlightbackground=accent, highlightthickness=1, padx=15, pady=12)
        info_frame.pack(fill=BOTH, expand=True, padx=20, pady=5)

        status_line = (
            "Статус сборки: КРИТИЧЕСКИЙ ВЗЛОМ"
            if is_horror else
            "Статус сборки: Финальный прототип серии (X).\nВсе права защищены контуром изоляции."
        )

        dossier_text = (
            "[ РАЗРАБОТЧИКИ ]\n"
            "  • Yura_X\n"
            "  • Gemini\n\n"
            "[ СПИСОК ДОЛЖНОСТНЫХ ЛИЦ ]\n"
            "  • Ю.П.К.\n"
            "  • Л.А.\n"
            "  • С-10\n"
            "  • Глутамин\n"
            "  • Vigital Galaxy\n\n"
            "----------------------------------------------\n"
            f"{status_line}"
        )


        Label(
            info_frame,
            text=dossier_text,
            font=("Courier New", 10, "bold"),
            bg=bg_card,
            fg=fg_text,
            justify=LEFT,
            anchor="nw"
        ).pack(fill=BOTH, expand=True)

        # Нижняя панель с кнопкой сайта и закрытием
        btn_row = Frame(about_win, bg=bg_main)
        btn_row.pack(fill=X, padx=20, pady=15)

        Button(
            btn_row,
            text="🌐 Страница проекта",
            font=("Courier New", 9, "bold"),
            bg=bg_card,
            fg=accent,
            activebackground=accent,
            activeforeground=bg_main,
            bd=1,
            relief=SOLID,
            cursor="hand2",
            padx=12,
            pady=5,
            command=lambda: webbrowser.open("https://yura-x.itch.io/biogenio")
        ).pack(side=LEFT)

        Button(
            btn_row,
            text="ЗАКРЫТЬ",
            font=("Courier New", 9, "bold"),
            bg=bg_card,
            fg=accent,
            activebackground=accent,
            activeforeground=bg_main,
            bd=1,
            relief=SOLID,
            cursor="hand2",
            padx=18,
            pady=5,
            command=about_win.destroy
        ).pack(side=RIGHT)
            
    def create_settings_tab(self):
        settings_frame = ttk.Frame(self.notebook)
        self.notebook.add(settings_frame, text="⚙️ Настройки")
        theme_frame = ttk.LabelFrame(settings_frame, text="Управление интерфейсом")
        theme_frame.pack(fill=X, padx=15, pady=15)
        
        ttk.Label(theme_frame, text="Доступные темы переключения стилей оформления среды:").pack(anchor=W, padx=10, pady=5)
        
        def toggle_hacker_theme():
            self.image_bg = "#000000"
            hacker_green = "#00FF00"
            dark_gray = "#111111"
            
            self.root.config(bg=self.image_bg)
            self.brush_color = hacker_green
            
            widgets = [self.formula_display, self.seq_result, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result, self.tax_display]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=self.image_bg, fg=hacker_green, insertbackground=hacker_green, font=("Courier New", 18))
            self.canvas.config(bg=self.image_bg)
            
            self.style.configure("Treeview", background=self.image_bg, foreground=hacker_green, fieldbackground=self.image_bg)
            self.style.map("Treeview", background=[("selected", dark_gray)], foreground=[("selected", hacker_green)])
            
            self.style.configure(".", background=self.image_bg, foreground=hacker_green, darkcolor=self.image_bg, lightcolor=self.image_bg, bordercolor=hacker_green)
            self.style.configure("TLabel", background=self.image_bg, foreground=hacker_green)
            self.style.configure("TLabelframe", background=self.image_bg, foreground=hacker_green, bordercolor=hacker_green)
            self.style.configure("TLabelframe.Label", background=self.image_bg, foreground=hacker_green)
            self.style.configure("TNotebook", background=self.image_bg, bordercolor=hacker_green)
            self.style.configure("TNotebook.Tab", background=dark_gray, foreground=hacker_green, bordercolor=hacker_green)
            self.style.map("TNotebook.Tab", background=[("selected", self.image_bg)], foreground=[("selected", hacker_green)])
            
            for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=dark_gray, foreground=hacker_green, bordercolor=hacker_green)
                self.style.map(btn_style, background=[("active", "#222222"), ("pressed", self.image_bg)])
                
            self.style.configure("TEntry", fieldbackground="#000000", foreground="#00FF00", insertcolor="#00FF00")
            self.style.configure("TCombobox", fieldbackground="#000000", foreground="#00FF00", insertcolor="#00FF00")
            
            # Обновление доски под тему MATRIX
            self.update_board_theme_colors("#000000", "#111111", "#00FF00", "#00FF00", "#00FF00")
            self.notebook.update()
            showinfo("MATRIX", "💀 Доступ получен.\nАктивирован хакерский режим терминала!")

        def toggle_circulatory_theme():
            bg_dark_burgundy = "#2b1115"
            bg_card_maroon = "#3d181e"
            arterial_red = "#ff3344"
            venous_blue = "#4477ff"
            light_rose = "#fcded9"
            
            self.image_bg = bg_card_maroon
            self.brush_color = arterial_red
            self.root.config(bg=bg_dark_burgundy)
            
            widgets = [self.seq_result, self.formula_display, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=bg_card_maroon, fg=light_rose, insertbackground=arterial_red)
            
            if self.cross_result: self.cross_result.config(fg=arterial_red)
            if self.blood_result: self.blood_result.config(fg=arterial_red)
            self.canvas.config(bg=self.image_bg)
            
            self.style.configure("Treeview", background=bg_card_maroon, foreground=light_rose, fieldbackground=bg_card_maroon)
            self.style.map("Treeview", background=[("selected", venous_blue)], foreground=[("selected", "white")])
            
            self.style.configure(".", background=bg_dark_burgundy, foreground=light_rose, darkcolor=bg_dark_burgundy, lightcolor=bg_dark_burgundy, bordercolor=bg_card_maroon)
            self.style.configure("TLabel", background=bg_dark_burgundy, foreground=light_rose)
            self.style.configure("TLabelframe", background=bg_dark_burgundy, foreground=light_rose, bordercolor=bg_card_maroon)
            self.style.configure("TLabelframe.Label", background=bg_dark_burgundy, foreground=arterial_red, font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background=bg_dark_burgundy, bordercolor=bg_card_maroon)
            self.style.configure("TNotebook.Tab", background=bg_card_maroon, foreground=light_rose, bordercolor=bg_dark_burgundy)
            self.style.map("TNotebook.Tab", background=[("selected", bg_dark_burgundy)], foreground=[("selected", arterial_red)])
            
            for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=bg_card_maroon, foreground=light_rose, bordercolor=arterial_red)
                self.style.map(btn_style, background=[("active", "#522028"), ("pressed", bg_dark_burgundy)], foreground=[("active", arterial_red)])
                
            self.style.configure("TEntry", fieldbackground=bg_card_maroon, foreground=light_rose, insertcolor=arterial_red)
            self.style.configure("TCombobox", fieldbackground=bg_card_maroon, foreground=light_rose, insertcolor=arterial_red)
            
            # Обновление доски под Кровеносную систему
            self.update_board_theme_colors(bg_dark_burgundy, bg_card_maroon, arterial_red, light_rose, venous_blue)
            self.notebook.update()
            showinfo("BioGenio", "🩸 Тема «Кровеносная система» активирована!\nИнтерфейс переведен в анатомический режим.")

        def toggle_chloroplast_theme():
            bg_deep_forest = "#0f2e1b"
            bg_thylakoid = "#1b4d32"
            stroma_neon = "#4eff8a"
            carotenoid_gold = "#ffd700"
            light_mint = "#e2f7eb"
            
            self.image_bg = bg_thylakoid
            self.brush_color = stroma_neon
            self.root.config(bg=bg_deep_forest)
            
            widgets = [self.formula_display, self.seq_result, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=bg_thylakoid, fg=light_mint, insertbackground=stroma_neon)
            
            if self.cross_result: self.cross_result.config(fg=stroma_neon)
            if self.blood_result: self.blood_result.config(fg=stroma_neon)
            self.canvas.config(bg=self.image_bg)
            
            self.style.configure("Treeview", background=bg_thylakoid, foreground=light_mint, fieldbackground=bg_thylakoid)
            self.style.map("Treeview", background=[("selected", carotenoid_gold)], foreground=[("selected", bg_deep_forest)])
            
            self.style.configure(".", background=bg_deep_forest, foreground=light_mint, darkcolor=bg_deep_forest, lightcolor=bg_deep_forest, bordercolor=bg_thylakoid)
            self.style.configure("TLabel", background=bg_deep_forest, foreground=light_mint)
            self.style.configure("TLabelframe", background=bg_deep_forest, foreground=light_mint, bordercolor=bg_thylakoid)
            self.style.configure("TLabelframe.Label", background=bg_deep_forest, foreground=stroma_neon, font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background=bg_deep_forest, bordercolor=bg_thylakoid)
            self.style.configure("TNotebook.Tab", background=bg_thylakoid, foreground=light_mint, bordercolor=bg_deep_forest)
            self.style.map("TNotebook.Tab", background=[("selected", bg_deep_forest)], foreground=[("selected", stroma_neon)])
            
            for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=bg_thylakoid, foreground=light_mint, bordercolor=stroma_neon)
                self.style.map(btn_style, background=[("active", "#226341"), ("pressed", bg_deep_forest)], foreground=[("active", stroma_neon)])
                
            self.style.configure("TEntry", fieldbackground=bg_thylakoid, foreground=light_mint, insertcolor=stroma_neon)
            self.style.configure("TCombobox", fieldbackground=bg_thylakoid, foreground=light_mint, insertcolor=stroma_neon)
            
            # Обновление доски под Хлоропласт
            self.update_board_theme_colors(bg_deep_forest, bg_thylakoid, stroma_neon, light_mint, carotenoid_gold)
            self.notebook.update()
            showinfo("BioGenio", "🌿 Тема «Хлоропласт» активирована!\nВключен фотосинтетический режим рабочей среды.")

        def toggle_barotrauma_theme():
            bg_abyss = "#0d1b1e"
            bg_submarine = "#1b3237"
            sonar_mint = "#4effd4"
            alarm_red = "#ff3344"
            light_mint = "#e6f7f4"
            
            self.image_bg = bg_submarine
            self.brush_color = sonar_mint
            self.root.config(bg=bg_abyss)
            
            widgets = [self.formula_display, self.seq_result, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=bg_submarine, fg=light_mint, insertbackground=sonar_mint)
            
            if self.cross_result: self.cross_result.config(fg=alarm_red)
            if self.blood_result: self.blood_result.config(fg=alarm_red)
            self.canvas.config(bg=self.image_bg)
            
            self.style.configure("Treeview", background=bg_submarine, foreground=light_mint, fieldbackground=bg_submarine)
            self.style.map("Treeview", background=[("selected", sonar_mint)], foreground=[("selected", bg_abyss)])
            
            self.style.configure(".", background=bg_abyss, foreground=light_mint, darkcolor=bg_abyss, lightcolor=bg_abyss, bordercolor=bg_submarine)
            self.style.configure("TLabel", background=bg_abyss, foreground=light_mint)
            self.style.configure("TLabelframe", background=bg_abyss, foreground=light_mint, bordercolor=bg_submarine)
            self.style.configure("TLabelframe.Label", background=bg_abyss, foreground=sonar_mint, font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background=bg_abyss, bordercolor=bg_submarine)
            self.style.configure("TNotebook.Tab", background=bg_submarine, foreground=light_mint, bordercolor=bg_abyss)
            self.style.map("TNotebook.Tab", background=[("selected", bg_abyss)], foreground=[("selected", sonar_mint)])
            
            for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=bg_submarine, foreground=light_mint, bordercolor=sonar_mint)
                self.style.map(btn_style, background=[("active", "#25454c"), ("pressed", bg_abyss)], foreground=[("active", sonar_mint)])
                
            self.style.configure("TEntry", fieldbackground=bg_submarine, foreground=light_mint, insertcolor=sonar_mint)
            self.style.configure("TCombobox", fieldbackground=bg_submarine, foreground=light_mint, insertcolor=sonar_mint)
            
            # Обновление доски под Баротравму
            self.update_board_theme_colors(bg_abyss, bg_submarine, sonar_mint, light_mint, alarm_red)
            self.notebook.update()
            showinfo("⚡ ВНИМАНИЕ ⚡", "⚓ Режим БАРОТРАУМА активирован!\nСистемы шлюзов стабильны. Давление в норме.")
            
        def toggle_be_theme():
            bg_dark_slate = "#2f4f4f"
            bg_slate_gray = "#708090"
            text_black = "black"
            accent_gold = "gold"
            sea_green = "sea green"
            medium_sea_green = "medium sea green"
            
            self.image_bg = bg_slate_gray
            self.brush_color = text_black  
            
            self.root.config(bg=bg_dark_slate)
            self.canvas.config(bg=self.image_bg)
            
            widgets = [self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=bg_slate_gray, fg=text_black, insertbackground="white", font=("Courier New", 18))
            
            if self.dict_display is not None:
                self.dict_display.config(bg=bg_slate_gray, fg=text_black, insertbackground="white", font=("Arial", 16))
            
            self.style.configure("Treeview", background=bg_slate_gray, foreground=text_black, fieldbackground=bg_slate_gray)
            self.style.map("Treeview", background=[("selected", bg_dark_slate)], foreground=[("selected", "white")])
            
            self.style.configure(".", background=bg_dark_slate, foreground="white", darkcolor=bg_dark_slate, lightcolor=bg_dark_slate, bordercolor=bg_slate_gray)
            self.style.configure("TLabel", background=bg_dark_slate, foreground="white")
            self.style.configure("TLabelframe", background=bg_dark_slate, foreground="white", bordercolor=bg_slate_gray)
            self.style.configure("TLabelframe.Label", background=bg_dark_slate, foreground=accent_gold, font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background=bg_dark_slate, bordercolor=bg_slate_gray)
            self.style.configure("TNotebook.Tab", background=bg_slate_gray, foreground=text_black, bordercolor=bg_dark_slate)
            self.style.map("TNotebook.Tab", background=[("selected", bg_dark_slate)], foreground=[("selected", "white")])
            
            for btn_style in ["Mint.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=sea_green, foreground="white", bordercolor=bg_dark_slate)
                self.style.map(btn_style, background=[("active", medium_sea_green), ("pressed", bg_dark_slate)], foreground=[("active", "white"), ("pressed", "white")])
            
            self.style.configure("Orange.TButton", background=accent_gold, foreground=bg_dark_slate, bordercolor=bg_dark_slate)
            self.style.map("Orange.TButton", background=[("active", "orange"), ("pressed", bg_dark_slate)], foreground=[("active", text_black)])
            
            self.style.configure("TEntry", fieldbackground=bg_slate_gray, foreground=text_black, insertcolor="white")
            self.style.configure("TCombobox", fieldbackground=bg_slate_gray, foreground=text_black, insertcolor="white")
            
            # Обновление доски под БЁ ТЕМУ
            self.update_board_theme_colors(bg_dark_slate, bg_slate_gray, accent_gold, text_black, "white")
            self.notebook.update()
            showinfo("УСПЕХ", "🎉 Промокод БЁ активирован!\nВключен премиальный тёмный режим!")

        def toggle_default_theme():
            self.image_bg = "white"
            self.brush_color = "black"
            self.root.config(bg="#f0f0f0")
            self.canvas.config(bg=self.image_bg)
            
            widgets = [self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg="white", fg="black", insertbackground="black", font=("Courier New", 18))
            if self.dict_display:
                self.dict_display.config(bg="white", fg="black", insertbackground="black", font=("Arial", 16))
                
            self.style.configure("Treeview", background="white", foreground="black", fieldbackground="white")
            self.style.map("Treeview", background=[("selected", "#0078d7")], foreground=[("selected", "white")])
            
            self.style.configure(".", background="#f0f0f0", foreground="black", darkcolor="#d9d9d9", lightcolor="#f0f0f0", bordercolor="#d9d9d9")
            self.style.configure("TLabel", background="#f0f0f0", foreground="black")
            self.style.configure("TLabelframe", background="#f0f0f0", foreground="black", bordercolor="#d9d9d9")
            self.style.configure("TLabelframe.Label", background="#f0f0f0", foreground="black", font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background="#f0f0f0", bordercolor="#d9d9d9")
            self.style.configure("TNotebook.Tab", background="#e1e1e1", foreground="black", bordercolor="#d9d9d9", padding=[8, 4])
            self.style.map("TNotebook.Tab", background=[("selected", "#f0f0f0")], foreground=[("selected", "black")])
            
            self.style.configure("Mint.TButton", background="#e1f5fe", foreground="black", bordercolor="#d9d9d9")
            self.style.configure("Orange.TButton", background="#ffe0b2", foreground="black", bordercolor="#d9d9d9")
            self.style.configure("Gray.TButton", background="#f5f5f5", foreground="black", bordercolor="#d9d9d9")
            
            for btn_style in ["Mint.TButton", "Orange.TButton", "Gray.TButton"]:
                self.style.map(btn_style, background=[("active", "#e1e1e1")], foreground=[("active", "black")])
                
            self.style.configure("TEntry", fieldbackground="white", foreground="black", insertcolor="black")
            self.style.configure("TCombobox", fieldbackground="white", foreground="black", insertcolor="black")
            
            # Возврат доски к классическим цветам
            self.update_board_theme_colors("#fcfbf7", "#ffecb3", "#ffd54f", "#2b1115", "#555555")
            self.notebook.update()
            showinfo("BioGenio", "☀️ Оригинальная светлая тема успешно восстановлена!")
            
        def toggle_copper_theme():
            bg_dark_city = "#1a1615"       
            bg_copper_plate = "#3a231a"    
            copper_glow = "#d47648"        
            metallic_dust = "#b5a29b"      
            
            self.image_bg = bg_copper_plate
            self.brush_color = copper_glow
            
            self.root.config(bg=bg_dark_city)
            self.canvas.config(bg=self.image_bg)
            
            widgets = [self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
            for text_widget in widgets:
                if text_widget is not None:
                    text_widget.config(bg=bg_copper_plate, fg=copper_glow, insertbackground=copper_glow, font=("Courier New", 18))
            if self.dict_display:
                self.dict_display.config(bg=bg_copper_plate, fg=metallic_dust, insertbackground=copper_glow, font=("Arial", 16))
            
            self.style.configure("Treeview", background=bg_copper_plate, foreground=metallic_dust, fieldbackground=bg_copper_plate)
            self.style.map("Treeview", background=[("selected", bg_dark_city)], foreground=[("selected", copper_glow)])
            
            self.style.configure(".", background=bg_dark_city, foreground=metallic_dust, darkcolor=bg_dark_city, lightcolor=bg_dark_city, bordercolor=bg_copper_plate)
            self.style.configure("TLabel", background=bg_dark_city, foreground=metallic_dust)
            self.style.configure("TLabelframe", background=bg_dark_city, foreground=metallic_dust, bordercolor=bg_copper_plate)
            self.style.configure("TLabelframe.Label", background=bg_dark_city, foreground=copper_glow, font=("Arial", 10, "bold"))
            self.style.configure("TNotebook", background=bg_dark_city, bordercolor=bg_copper_plate)
            self.style.configure("TNotebook.Tab", background=bg_copper_plate, foreground=metallic_dust, bordercolor=bg_dark_city)
            self.style.map("TNotebook.Tab", background=[("selected", bg_dark_city)], foreground=[("selected", copper_glow)])
            
            for btn_style in ["Mint.TButton", "Gray.TButton"]:
                self.style.configure(btn_style, background=bg_copper_plate, foreground=copper_glow, bordercolor=copper_glow)
                self.style.map(btn_style, background=[("active", "#4d2f23"), ("pressed", bg_dark_city)], foreground=[("active", copper_glow)])
            
            self.style.configure("Orange.TButton", background=copper_glow, foreground=bg_dark_city, bordercolor=bg_dark_city)
            self.style.map("Orange.TButton", background=[("active", "#f08f5d"), ("pressed", bg_dark_city)], foreground=[("active", bg_dark_city)])
            
            self.style.configure("TEntry", fieldbackground=bg_copper_plate, foreground=copper_glow, insertcolor=copper_glow)
            self.style.configure("TCombobox", fieldbackground=bg_copper_plate, foreground=copper_glow, insertcolor=copper_glow)
            
            # Обновление доски под Механизм
            self.update_board_theme_colors(bg_dark_city, bg_copper_plate, copper_glow, metallic_dust, copper_glow)
            self.notebook.update()
            showinfo("Механизм", " \nИндустриальная тема успешно активирована!")

        # Упаковка элементов интерфейса на экран настроек
        self.btn_be = ttk.Button(theme_frame, text="БЁ ТЕМА", command=toggle_be_theme, style="Gray.TButton")
        self.btn_be.pack(anchor=W, padx=10, pady=5)
        
        self.btn_hacker = ttk.Button(theme_frame, text="MATRIX (ХАКЕР)", command=toggle_hacker_theme, style="Gray.TButton")
        self.btn_hacker.pack(anchor=W, padx=10, pady=5)
        
        self.btn_default = ttk.Button(theme_frame, text="ОРИГИНАЛЬНАЯ ТЕМА", command=toggle_default_theme, style="Gray.TButton")
        self.btn_default.pack(anchor=W, padx=10, pady=5)
        
        self.btn_barotrauma_theme = ttk.Button(theme_frame, text="БАРОТРАУМА", command=toggle_barotrauma_theme, style="Gray.TButton")
        self.btn_barotrauma_theme.pack(anchor=W, padx=10, pady=5)

        self.btn_chloroplast_theme = ttk.Button(theme_frame, text="ХЛОРОПЛАСТ", command=toggle_chloroplast_theme, style="Gray.TButton")
        self.btn_chloroplast_theme.pack(anchor=W, padx=10, pady=5)

        self.btn_circulatory_theme = ttk.Button(theme_frame, text="КРОВЕНОСНАЯ СИСТЕМА", command=toggle_circulatory_theme, style="Gray.TButton")
        self.btn_circulatory_theme.pack(anchor=W, padx=10, pady=5)

        self.btn_copper = ttk.Button(theme_frame, text="МЕХАНИЗМ", command=toggle_copper_theme, style="Gray.TButton")
        self.btn_copper.pack(anchor=W, padx=10, pady=5)
        
        about_frame = ttk.LabelFrame(settings_frame, text="Сведения о системе")
        about_frame.pack(fill=X, padx=15, pady=10)

        about_btn_row = ttk.Frame(about_frame)
        about_btn_row.pack(fill=X, padx=10, pady=8)

        ttk.Button(
            about_btn_row,
            text="ℹ️ О программе",
            command=self.show_about_window,
            style="Mint.TButton"
        ).pack(side=LEFT, padx=(0, 8))

        ttk.Button(
            about_btn_row,
            text="🧪 Тестировщики",
            command=self.show_testers_window,
            style="Orange.TButton"
        ).pack(side=LEFT)

    def update_board_theme_colors(self, board_bg, card_bg, card_outline, card_fg, line_color):
        self.board_bg = board_bg
        self.card_bg = card_bg
        self.card_outline = card_outline
        self.card_fg = card_fg
        self.line_color = line_color
        
        # Перекрашиваем фон самой доски
        self.board_canvas.config(bg=board_bg)
        
        # Перекрашиваем уже созданные элементы на доске
        self.board_canvas.itemconfig("board_rect", fill=card_bg, outline=card_outline)
        self.board_canvas.itemconfig("board_text", fill=card_fg)
        self.board_canvas.itemconfig("board_line", fill=line_color)
        
        

        
"""Визуальная новелла 'Проект Х.Е.Л.Л.-0' (отдельный модуль для BioGenio Prototype-X) """
    
class HellVisualNovel:

    def __init__(self, app):
        self.app = app
        self.root = app.root
        self.base_dir = os.path.dirname(os.path.abspath(__file__))
        self.assets_dir = os.path.join(self.base_dir, "vn_assets")

        self.player_name = getattr(app, "player_name", "Лаборант") or "Лаборант"
        self.player_gender = getattr(app, "player_gender", "М")

        self.desk_lamp_on = True
        self.room_power_on = True
        self.mission1_done = False
        self.mission2_done = False
        self.mission3_done = False
        self.second_task_type = None  # "s10_dna" или "yupk_cocoa"

        self.chosen_bacterium_name = ""
        self.generated_seq = ""
        self.expected_peptide_str = ""
        self.named_protein = ""
        self.tk_images = []
        self.is_compact_layout = False

        self.btn_bg = "#132236"
        self.btn_active = "#0e7490"

        self.win = Toplevel(self.root)
        self.win.title("ПРОЕКТ Х.Е.Л.Л.-0 // КОРПОРАЦИЯ БИОФАГ")
        self.win.transient(self.root)
        self.win.config(bg="#070c12")
        self.win.update_idletasks()

        self.scr_w = self.win.winfo_screenwidth()
        self.scr_h = self.win.winfo_screenheight() - 80  # Учитываем панель задач и уменьшаем высоту на 20px
        self.win.geometry(f"{self.scr_w}x{self.scr_h}+0+0")


        # Верхняя шапка терминала
        self.top_bar = Frame(self.win, bg="#0d1622", height=36, highlightbackground="#22d3ee", highlightthickness=1)
        self.top_bar.pack(fill=X, padx=10, pady=(8, 4))

        self.lbl_location = Label(self.top_bar, text="ЛОКАЦИЯ: ШЛЮЗ КОРПОРАЦИИ «БИОФАГ»", font=("Courier New", 11, "bold"), bg="#0d1622", fg="#22d3ee")
        self.lbl_location.pack(side=LEFT, padx=12, pady=5)

        Button(
            self.top_bar, text="✖ Свернуть новеллу", font=("Courier New", 9, "bold"),
            bg="#132236", fg="#e2f1f8", cursor="hand2", command=self.win.lower
        ).pack(side=RIGHT, padx=10)

        self.lbl_staff = Label(self.top_bar, text=f"СОТРУДНИК: {self.player_name} [{self.player_gender}]", font=("Courier New", 10, "bold"), bg="#0d1622", fg="#e2f1f8")
        self.lbl_staff.pack(side=RIGHT, padx=12)

        # Главный рабочий контейнер
        self.main_stage = Frame(self.win, bg="#070c12")
        self.main_stage.pack(fill=BOTH, expand=True, padx=10, pady=(4, 10))

        # 1. Левая колонка: Полный портрет говорящего персонажа
        self.left_char_frame = Frame(self.main_stage, width=280, bg="#0d1622", highlightbackground="#22d3ee", highlightthickness=1)
        self.char_canvas = Canvas(self.left_char_frame, width=276, height=self.scr_h - 90, bg="#080e17", highlightthickness=0)
        self.char_canvas.pack(fill=BOTH, expand=True)

        # 2. Центральная колонка: Просторный диалоговый терминал
        self.center_dialog_frame = Frame(self.main_stage, bg="#0d1622", highlightbackground="#22d3ee", highlightthickness=1, padx=14, pady=12)
        self.speaker_lbl = Label(self.center_dialog_frame, text="", font=("Courier New", 14, "bold"), bg="#0d1622", fg="#22d3ee", anchor=W)
        self.speaker_lbl.pack(fill=X, pady=(0, 10))

        self.text_box = Text(
            self.center_dialog_frame, wrap=WORD, font=("Courier New", 13),
            bg="#080e17", fg="#e2f1f8", bd=0, padx=12, pady=12, cursor="hand2"
        )
        self.text_box.pack(fill=BOTH, expand=True)
        self.text_box.config(state=DISABLED)

        # 3. Правая колонка: Сцена (сверху) + Кнопки выбора (снизу)
        self.right_col_frame = Frame(self.main_stage, width=480, bg="#070c12")

        # Стартовый полноэкранный холст для заставки гермодверей и главного зала
        self.canvas_w = self.scr_w - 24
        self.canvas_h = self.scr_h - 75
        self.canvas = Canvas(self.main_stage, width=self.canvas_w, height=self.canvas_h, bg="#05080d", highlightthickness=2, highlightbackground="#22d3ee")
        self.canvas.pack(fill=BOTH, expand=True)

        self.choices_frame = Frame(self.right_col_frame, bg="#0d1622", highlightbackground="#22d3ee", highlightthickness=1, padx=10, pady=10)

        self.typing_state = {"after_id": None, "full_text": "", "done": False, "on_done": None}
        self.text_box.bind("<Button-1>", self.finish_typing_now)
        self.win.bind("<F12>", self.open_cheat_console)

        self.set_mood_theme("lab")
        self.play_hermetic_doors()
        
    def open_cheat_console(self, event=None):
        """Секретная консоль директора Ю.П.К. (доступна ТОЛЬКО после пароля в А.М.Ё.Б.А.)"""
        if not getattr(self.app, "is_verified_yupk", False):
            return
        cheat_win = Toplevel(self.win)
        cheat_win.title("💻 КОНСОЛЬ РАЗРАБОТЧИКА // БИОФАГ")
        cheat_win.geometry("420x250")
        cheat_win.resizable(False, False)
        cheat_win.transient(self.win)
        cheat_win.config(bg="#060b12")

        Label(cheat_win, text="[ ВВЕДИТЕ ЧИТ-КОД ]", font=("Courier New", 11, "bold"), bg="#060b12", fg="#22d3ee").pack(pady=(10, 4))
        Label(
            cheat_win,
            text="Доступные коды:\n"
                 "• тьма    — погрузить лабораторию во тьму\n"
                 "• свет    — мгновенно починить свет\n"
                 "• skip1   — завершить Миссию №1\n"
                 "• alert   — включить красный режим тревоги\n"
                 "• lab     — вернуть спокойный бирюзовый режим",
            font=("Courier New", 9), bg="#060b12", fg="#94a3b8", justify=LEFT
        ).pack(pady=4, padx=14)

        c_ent = Entry(cheat_win, font=("Courier New", 12, "bold"), bg="#0d1622", fg="#22d3ee", insertbackground="#22d3ee", justify=CENTER)
        c_ent.pack(fill=X, padx=20, pady=8)
        c_ent.focus_set()

        def run_cheat(e=None):
            code = c_ent.get().strip().lower()
            cheat_win.destroy()
            if code in ("свет", "light", "iddqd"):
                self.canvas.unbind("<Button-1>")
                self.canvas.unbind("<B1-Motion>")
                self.win.unbind("<space>")
                for w in self.canvas.winfo_children():
                    w.destroy()
                self.power_restored_success("[ЧИТ-КОД]: Питание восстановлено принудительно!")
            elif code in ("тьма", "dark", "свет офф"):
                self.exit_fullscreen_minigame()
                self.set_mood_theme("alert")
                self.room_power_on = False
                self.render_office_canvas()
                self.type_dialogue(
                    "yupk",
                    "[ШИФРОВКА] Ю.П.К. [В ТЕМНОТЕ]",
                    "#ff4444",
                    "— И так, это тво... — он не успел договорить, свет во всём кабинете резко погас.\n— Ох, ладно, сходи и включи свет.",
                    on_done=lambda: self.add_choice_btn("⚡ Пойти к щитку и восстановить питание", self.trigger_random_power_minigame, bg="#550000")
                )

            elif code == "skip1":
                self.exit_fullscreen_minigame()
                self.chosen_bacterium_name = self.chosen_bacterium_name or "Cheat-Depison-X"
                self.named_protein = self.named_protein or "Чит-Белок-01"
                self.mission1_done = True
                self.render_office_canvas()
                self.mission1_complete_scene()
            elif code == "alert":
                self.set_mood_theme("alert")
            elif code == "lab":
                self.set_mood_theme("lab")
            else:
                showwarning("Консоль", f"Неизвестный чит-код: {code}", parent=self.win)

        c_ent.bind("<Return>", run_cheat)
        Button(cheat_win, text="▶ ВЫПОЛНИТЬ", font=("Courier New", 10, "bold"), bg="#0e7490", fg="white", cursor="hand2", command=run_cheat).pack(pady=4)

    def load_asset(self, filename, size=None, transparent_black=False):
        """Безопасная подгрузка текстуры из папки vn_assets/"""
        path = os.path.join(self.assets_dir, filename)
        if os.path.exists(path):
            try:
                img = PILImage.open(path).convert("RGBA")
                if transparent_black:
                    datas = img.getdata()
                    img.putdata([
                        (0, 0, 0, 0) if (r < 25 and g < 25 and b < 25) else (r, g, b, a)
                        for (r, g, b, a) in datas
                    ])
                if size:
                    img = img.resize(size, PILImage.Resampling.NEAREST)
                tk_img = ImageTk.PhotoImage(img)
                self.tk_images.append(tk_img)
                return tk_img
            except Exception:
                pass
        return None

    def switch_to_three_column_layout(self):
        """Плавно перестраивает экран из полноэкранной заставки в 3-колоночный режим (Портрет | Диалог | Сцена + Кнопки)"""
        if self.is_compact_layout:
            return
        self.is_compact_layout = True

        self.canvas.pack_forget()

        # Собираем 3 колонки
        self.left_char_frame.pack(side=LEFT, fill=Y, padx=(0, 8))
        self.left_char_frame.pack_propagate(False)

        self.right_col_frame.pack(side=RIGHT, fill=Y, padx=(8, 0))
        self.right_col_frame.pack_propagate(False)

        self.center_dialog_frame.pack(side=LEFT, fill=BOTH, expand=True)

        # Переносим монитор сцены в правую колонку вверх, а кнопки — под него
        self.canvas_w = 476
        self.canvas_h = 270
        self.canvas.config(width=self.canvas_w, height=self.canvas_h)
        self.canvas.pack(in_=self.right_col_frame, side=TOP, pady=(0, 8))
        self.choices_frame.pack(fill=BOTH, expand=True)

        # Перерисовываем уменьшенный фон зала в правом мониторе
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()
        
    def enter_fullscreen_minigame(self):
        """Разворачивает игровой холст на весь экран для мини-игр"""
        self.is_compact_layout = False
        self.left_char_frame.pack_forget()
        self.center_dialog_frame.pack_forget()
        self.right_col_frame.pack_forget()
        self.choices_frame.pack_forget()

        self.canvas_w = self.scr_w - 24
        self.canvas_h = self.scr_h - 80
        self.canvas.config(width=self.canvas_w, height=self.canvas_h)
        self.canvas.pack(in_=self.main_stage, fill=BOTH, expand=True)

        # Компактная плашка с инструкцией и кнопками снизу под большим экраном
        self.mg_bottom_bar = Frame(self.main_stage, bg="#0d1622", highlightbackground="#22d3ee", highlightthickness=1, pady=6)
        self.mg_bottom_bar.pack(fill=X, pady=(6, 0))
        self.mg_status_lbl = Label(self.mg_bottom_bar, text="", font=("Courier New", 12, "bold"), bg="#0d1622", fg="#22d3ee")
        self.mg_status_lbl.pack(side=LEFT, padx=14)
        self.mg_btn_box = Frame(self.mg_bottom_bar, bg="#0d1622")
        self.mg_btn_box.pack(side=RIGHT, padx=14)

    def exit_fullscreen_minigame(self):
        """Возвращает 3-колоночный режим новеллы после завершения мини-игры"""
        if hasattr(self, "mg_bottom_bar") and self.mg_bottom_bar.winfo_exists():
            self.mg_bottom_bar.destroy()
        self.switch_to_three_column_layout()

    def set_mood_theme(self, mode="lab"):
        """Переключает атмосферу новеллы: 'lab' (спокойный бирюзово-графитовый) или 'alert' (аварийный красный)"""
        if mode == "alert":
            bg_main = "#080000"
            bg_panel = "#120000"
            bg_box = "#060000"
            accent = "#ff2a2a"
            fg_text = "#ffe0e0"
            self.btn_bg = "#260000"
            self.btn_active = "#990000"
        else:
            bg_main = "#070c12"
            bg_panel = "#0d1622"
            bg_box = "#080e17"
            accent = "#22d3ee"
            fg_text = "#e2f1f8"
            self.btn_bg = "#132236"
            self.btn_active = "#0e7490"

        self.win.config(bg=bg_main)
        self.main_stage.config(bg=bg_main)
        self.right_col_frame.config(bg=bg_main)
        self.top_bar.config(bg=bg_panel, highlightbackground=accent)
        self.lbl_location.config(bg=bg_panel, fg=accent)
        self.lbl_staff.config(bg=bg_panel, fg=fg_text)

        self.left_char_frame.config(bg=bg_panel, highlightbackground=accent)
        self.char_canvas.config(bg=bg_box)

        self.center_dialog_frame.config(bg=bg_panel, highlightbackground=accent)
        self.speaker_lbl.config(bg=bg_panel)
        self.text_box.config(bg=bg_box, fg=fg_text)

        self.canvas.config(highlightbackground=accent)
        self.choices_frame.config(bg=bg_panel, highlightbackground=accent)

    def set_speaker_badge(self, speaker_key, title_text, color="#ff3333"):
        """Показывает имя говорящего в центре и его полный спрайт в левой колонке"""
        self.speaker_lbl.config(text=title_text, fg=color)
        self.char_canvas.delete("all")
        ch_h = self.char_canvas.winfo_height() or (self.scr_h - 100)
        spr_size = (255, min(460, ch_h - 20))

        spr = None
        if speaker_key == "yupk":
            spr = self.load_asset("yupk.png", spr_size, transparent_black=True)
        elif speaker_key == "yupk_spr":
            spr = self.load_asset("yupk_spr.png", spr_size, transparent_black=True) or self.load_asset("yupk.png", spr_size, transparent_black=True)
        elif speaker_key == "s10":
            spr = self.load_asset("s10.png", spr_size, transparent_black=True) or self.load_asset("c-10.png", spr_size, transparent_black=True)
        elif speaker_key == "glutamine":
            # Глутамин каждый раз появляется в одном из 5 галстуков/бабочек!
            cag_file = random.choice(["cag-bluegal.png", "cag-green.png", "cag-orange.png", "cag-red.png", "cag-redgal.png"])
            spr = self.load_asset(cag_file, spr_size, transparent_black=True)
        elif speaker_key == "la":
            la_file = random.choice(["lozovski.png", "lozovski-flower.png"])
            spr = self.load_asset(la_file, spr_size, transparent_black=True)
        elif speaker_key == "barista":
            spr = self.load_asset("barista.png", spr_size, transparent_black=True)
        elif speaker_key == "canadian":
            spr = self.load_asset("canadian.png", spr_size, transparent_black=True)
        elif speaker_key == "chehov":
            spr = self.load_asset("chehov.png", spr_size, transparent_black=True)
        elif speaker_key == "robert":
            spr = self.load_asset("robert.png", spr_size, transparent_black=True)
        elif speaker_key == "severo":
            spr = self.load_asset("severo-canadian.png", spr_size, transparent_black=True)

        if spr:
            self.char_canvas.create_image(138, ch_h // 2, image=spr)
        else:
            self.char_canvas.create_text(138, ch_h // 2, text="🧬\nТЕРМИНАЛ\nБИОФАГ", font=("Courier New", 16, "bold"), fill=color, justify=CENTER)

    def clear_choices(self):
        for w in self.choices_frame.winfo_children():
            w.destroy()

    def add_choice_btn(self, text, command, bg=None):
        btn_color = bg if bg else getattr(self, "btn_bg", "#132236")
        Button(
            self.choices_frame,
            text=f"▶ {text}",
            font=("Courier New", 10, "bold"),
            bg=btn_color,
            fg="#e2f1f8",
            activebackground=getattr(self, "btn_active", "#0e7490"),
            activeforeground="white",
            anchor=W,
            bd=1,
            relief=SOLID,
            cursor="hand2",
            padx=10,
            pady=4,
            command=command
        ).pack(fill=X, pady=2)

    def type_dialogue(self, speaker_key, speaker_title, color, text, on_done=None):
        """Плавная печать реплики в диалоговом окне"""
        if self.typing_state["after_id"]:
            self.win.after_cancel(self.typing_state["after_id"])

        self.clear_choices()
        self.set_speaker_badge(speaker_key, speaker_title, color)
        self.typing_state["full_text"] = text
        self.typing_state["done"] = False
        self.typing_state["on_done"] = on_done

        self.text_box.config(state=NORMAL)
        self.text_box.delete(1.0, END)
        self.text_box.config(state=DISABLED)

        def step(idx=0):
            if not self.win.winfo_exists():
                return
            if idx < len(text):
                self.text_box.config(state=NORMAL)
                self.text_box.insert(END, text[idx])
                self.text_box.see(END)
                self.text_box.config(state=DISABLED)
                self.typing_state["after_id"] = self.win.after(18, step, idx + 1)
            else:
                self.typing_state["done"] = True
                if on_done:
                    on_done()

        step()

    def finish_typing_now(self, event=None):
        if not self.typing_state["done"]:
            if self.typing_state["after_id"]:
                self.win.after_cancel(self.typing_state["after_id"])
            self.text_box.config(state=NORMAL)
            self.text_box.delete(1.0, END)
            self.text_box.insert(END, self.typing_state["full_text"])
            self.text_box.config(state=DISABLED)
            self.typing_state["done"] = True
            if self.typing_state["on_done"]:
                self.typing_state["on_done"]()

    # =========================================================================
    # СЦЕНА 1: АНИМАЦИЯ ГЕРМОДВЕРЕЙ "БИОФАГ" И ЗНАКОМСТВО
    # =========================================================================
    def draw_main_hall_backdrop(self):
        """Отрисовка главного зала БИОФАГ с двумя фигурами спиной"""
        bg_img = self.load_asset("bg_lab.png", (self.canvas_w, self.canvas_h))
        if bg_img:
            self.canvas.create_image(0, 0, anchor=NW, image=bg_img, tags="hall_bg")
            return

        # Запасной процедурный фон зала БИОФАГ
        self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#0b101d", outline="", tags="hall_bg")
        # Светящаяся кольцевая плазмида на заднем плане
        self.canvas.create_oval(250, 20, 646, 360, outline="#22d3ee", width=8, tags="hall_bg")
        self.canvas.create_oval(275, 45, 621, 335, outline="#0ea5e9", width=3, dash=(8, 6), tags="hall_bg")
        # Пол
        self.canvas.create_rectangle(0, 320, self.canvas_w, self.canvas_h, fill="#111827", outline="#1e293b", width=2, tags="hall_bg")

        # Силуэт девушки (Эс десять) слева от центра
        self.canvas.create_rectangle(375, 225, 425, 375, fill="#d1d5db", outline="#111827", width=2, tags="hall_bg")  # халат
        self.canvas.create_oval(382, 180, 418, 222, fill="#1f1418", outline="", tags="hall_bg")  # волосы
        self.canvas.create_rectangle(386, 176, 414, 184, fill="#9d174d", outline="", tags="hall_bg")  # бантик

        # Силуэт мужчины в сером пальто (Ю.П.К.) справа от центра
        self.canvas.create_rectangle(455, 210, 520, 385, fill="#6b7280", outline="#111827", width=2, tags="hall_bg")  # серое пальто
        self.canvas.create_oval(466, 162, 508, 208, fill="#4a2c18", outline="", tags="hall_bg")  # каштановые волосы

    def play_hermetic_doors(self):
        """Плавная анимация раздвижения гермодверей с надписью БИОФАГ"""
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()

        half_w = self.canvas_w // 2
        self.canvas.create_rectangle(0, 0, half_w, self.canvas_h, fill="#1f2428", outline="#000000", width=3, tags="door_left")
        self.canvas.create_rectangle(half_w, 0, self.canvas_w, self.canvas_h, fill="#1f2428", outline="#000000", width=3, tags="door_right")

        for y in range(0, self.canvas_h, 40):
            self.canvas.create_rectangle(half_w - 14, y, half_w, y + 20, fill="#eab308", outline="", tags="door_left")
            self.canvas.create_rectangle(half_w, y + 20, half_w + 14, y + 40, fill="#eab308", outline="", tags="door_right")

        self.canvas.create_text(half_w - 65, self.canvas_h // 2, text="БИО", font=("Courier New", 38, "bold"), fill="#e5e7eb", tags="door_left")
        self.canvas.create_text(half_w + 65, self.canvas_h // 2, text="ФАГ", font=("Courier New", 38, "bold"), fill="#22c55e", tags="door_right")

        self.speaker_lbl.config(text="[ ГЕРМОШЛЮЗ БИОФАГ // РАЗБЛОКИРОВКА ]", fg="#22c55e")

        def animate_open(step=0):
            if not self.win.winfo_exists():
                return
            if step < 48:
                speed = 4 + (step // 4)
                self.canvas.move("door_left", -speed, 0)
                self.canvas.move("door_right", speed, 0)
                self.win.after(28, animate_open, step + 1)
            else:
                self.canvas.delete("door_left")
                self.canvas.delete("door_right")
                self.scene_1_intro_1()

        self.win.after(700, animate_open)

    def scene_1_intro_1(self):
        self.lbl_location.config(text="ЛОКАЦИЯ: ГЛАВНЫЙ ЗАЛ ЛАБОРАТОРИИ «БИОФАГ»")
        # Даём 1.8 секунды полюбоваться полноэкранной сценой зала, затем переходим в 3-колоночный режим
        self.win.after(1800, self._start_hall_dialogue)

    def _start_hall_dialogue(self):
        self.switch_to_three_column_layout()
        self.type_dialogue(
            "yupk",
            "[ МУЖЧИНА В СЕРОМ ПАЛЬТО ]",
            "#9ca3af",
            "— О, новичок, как тебя зовут? — обращается мужчина с каштановыми волосами и в сером пальто, оборачиваясь от центрального терминала.",
            on_done=lambda: self.add_choice_btn(f"«Меня зовут {self.player_name}, я новый сотрудник... А Вы...»", self.scene_1_intro_2)
        )

    def scene_1_intro_2(self):
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— О, как это не тактично с моей стороны, я [ШИФРОВКА] Ю.П.К. А это моя напарница [ШИФРОВКА] Эс десять.",
            on_done=lambda: self.add_choice_btn("Слушать дальше", self.scene_1_intro_2_s10)
        )

    def scene_1_intro_2_s10(self):
        self.type_dialogue(
            "s10",
            "[ШИФРОВКА] Эс десять",
            "#f472b6",
            f"— Приятно познакомиться, {self.player_name}.",
            on_done=lambda: self.add_choice_btn("Слушать дальше", self.scene_1_intro_3)
        )

    def scene_1_intro_3(self):
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— Мы работаем над проектом H.E.L.L.-НОЛЬ, согласись, название не слишком оптимистическое... ",
            on_done=lambda: self.add_choice_btn("Ответить на вопрос", self.scene_1_intro_4_s10)
        )

    def scene_1_intro_4_s10(self):
        self.type_dialogue(
            "s10",
            "[ШИФРОВКА] Эс десять",
            "#f472b6",
            "Но так решил маркетинговый центр, да и [ШИФРОВКА] Глутамин говорит, что это звучит масштабно. Мы биохимики...\n— А ты кем работаешь?",
            on_done=self.show_role_choices
        )

    def show_role_choices(self):
        self.add_choice_btn("БИОХИМИК [Рекомендуется]", self.choose_biochemist, bg="#143d26")
        self.add_choice_btn("БОТАНИК", lambda: self.branch_placeholder("БОТАНИК"))
        self.add_choice_btn("СОТРУДНИК БЕЗОПАСНОСТИ", lambda: self.branch_placeholder("СОТРУДНИК БЕЗОПАСНОСТИ"))
        self.add_choice_btn("«Я сантехник, пришёл менять лампочки»", self.choose_plumber)
        if self.player_gender == "Плинтус":
            self.add_choice_btn("ПРОДАВЕЦ ПЛИНТУСА [Секретный выбор]", self.start_plinth_branch, bg="#3b1d0e")
    
    def choose_plumber(self):
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— Ну... что тут можно сказать... Иди меняй, — пожмёт плечами Ю.П.К.",
            on_done=lambda: self.add_choice_btn("Вернуться к выбору роли", self.show_role_choices)
        )

    def branch_placeholder(self, branch_name):
        self.type_dialogue(
            "yupk",
            "[СИСТЕМА ПРОТОТИПА]",
            "#ffd700",
            f"Ветка «{branch_name}» зафиксирована в сценарии и будет добавлена позже. Сейчас доступна основная линия «БИОХИМИК».",
            on_done=self.show_role_choices
        )

    def choose_biochemist(self):
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— О, отлично! Ты как раз по адресу. Проходи.",
            on_done=lambda: self.win.after(900, self.fade_to_office)
        )

    def fade_to_office(self):
        self.canvas.delete("all")
        self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#000000", outline="")
        self.speaker_lbl.config(text="[ ПЕРЕХОД В СЕКТОР БИОХИМИИ... ]", fg="#888888")
        self.win.after(800, self.enter_office_room)

    def enter_office_room(self):
        self.lbl_location.config(text="ЛОКАЦИЯ: КАБИНЕТ БИОХИМИКА (ИНТЕРАКТИВНЫЙ РЕЖИМ)")
        if random.random() < 0.35:
            self.set_mood_theme("alert")
            self.room_power_on = False
            self.render_office_canvas()
            self.type_dialogue(
                "yupk",
                "[ШИФРОВКА] Ю.П.К. [В ТЕМНОТЕ]",
                "#ff4444",
                "— И так, это тво... — он не успел договорить, свет во всём кабинете резко погас.\n— Ох, ладно, сходи и включи свет.",
                on_done=lambda: self.add_choice_btn("⚡ Пойти к щитку и восстановить питание", self.trigger_random_power_minigame, bg="#550000")
            )
            
        else:
            self.room_power_on = True
            self.render_office_canvas()
            self.type_dialogue(
                "yupk",
                "[ШИФРОВКА] Ю.П.К.",
                "#38bdf8",
                "— Это твой кабинет. Осмотрись.",
                on_done=self.show_office_actions
            )

    def render_office_canvas(self):
        self.canvas.delete("all")
        if not self.room_power_on:
            self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#030305", outline="")
            self.canvas.create_text(self.canvas_w // 2, self.canvas_h // 2, text="[ ПИТАНИЕ ОТКЛЮЧЕНО // ТЕМНОТА ]", font=("Courier New", 16, "bold"), fill="#ff2a2a")
            return

        office_img = self.load_asset("office.png", (self.canvas_w, self.canvas_h))
        if office_img:
            self.canvas.create_image(0, 0, anchor=NW, image=office_img)
        else:
            self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#111827", outline="")
            self.canvas.create_polygon(40, 420, 140, 270, 760, 270, 860, 420, fill="#334155", outline="#475569")
            self.canvas.create_rectangle(170, 140, 360, 265, fill="#082f49", outline="#38bdf8", width=3)
            self.canvas.create_text(265, 200, text="KATTGCI...\n~ ~ ~ ~ ~", font=("Courier New", 11), fill="#38bdf8")
            self.canvas.create_rectangle(385, 175, 495, 265, fill="#14532d", outline="#4ade80", width=3)
            self.canvas.create_text(440, 220, text="Bio\nGenio", font=("Courier New", 14, "bold"), fill="#86efac")
            self.canvas.create_line(640, 270, 665, 160, 600, 130, fill="#94a3b8", width=5)
            self.canvas.create_polygon(570, 145, 620, 115, 635, 155, fill="#64748b", outline="white")
            self.canvas.create_rectangle(725, 255, 795, 275, fill="#64748b", outline="white")
            self.canvas.create_line(775, 255, 775, 165, 745, 150, fill="#94a3b8", width=6)

        if not self.desk_lamp_on:
            self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#000000", stipple="gray50", outline="")
            self.canvas.create_text(130, 25, text="💡 Настольная лампа: ВЫКЛ", font=("Courier New", 9, "bold"), fill="#94a3b8")
        else:
            self.canvas.create_text(130, 25, text="💡 Настольная лампа: ВКЛ", font=("Courier New", 9, "bold"), fill="#fde047")

        w, h = self.canvas_w, self.canvas_h
        self.canvas.create_rectangle(int(w * 0.42), int(h * 0.40), int(w * 0.57), int(h * 0.66), fill="", outline="", tags="zone_biogenio")
        self.canvas.create_rectangle(int(w * 0.60), int(h * 0.22), int(w * 0.78), int(h * 0.66), fill="", outline="", tags="zone_lamp")
        self.canvas.create_rectangle(int(w * 0.79), int(h * 0.30), int(w * 0.94), int(h * 0.70), fill="", outline="", tags="zone_micro")

        self.canvas.tag_bind("zone_biogenio", "<Button-1>", lambda e: self.focus_main_biogenio())
        self.canvas.tag_bind("zone_lamp", "<Button-1>", lambda e: self.toggle_desk_lamp())
        self.canvas.tag_bind("zone_micro", "<Button-1>", lambda e: self.start_mission_1_briefing())

        for tag in ("zone_biogenio", "zone_lamp", "zone_micro"):
            self.canvas.tag_bind(tag, "<Enter>", lambda e: self.canvas.config(cursor="hand2"))
            self.canvas.tag_bind(tag, "<Leave>", lambda e: self.canvas.config(cursor=""))

    def toggle_desk_lamp(self):
        self.desk_lamp_on = not self.desk_lamp_on
        self.render_office_canvas()
        state_str = "включили" if self.desk_lamp_on else "выключили"
        self.type_dialogue("none", "[ ОСМОТР КАБИНЕТА ]", "#fde047", f"Вы {state_str} настольную лампу.", on_done=self.show_office_actions)

    def focus_main_biogenio(self):
        self.root.deiconify()
        self.root.lift()
        showinfo("Терминал BioGenio", "Вы переключились на рабочий терминал BioGenio!")

    def show_office_actions(self):
        self.clear_choices()
        if not self.mission1_done:
            self.add_choice_btn("🔬 Посмотреть в микроскоп (Задание Ю.П.К.: Bacterio-Depison)", self.start_mission_1_briefing, bg="#143d26")
        else:
            if not self.mission2_done:
                self.add_choice_btn("▶ Продолжить смену (Задание №2)", self.start_mission_2_branch, bg="#0e7490")
            elif not self.mission3_done:
                self.add_choice_btn("▶ Продолжить смену (Задание №3)", self.start_mission_3_branch, bg="#0e7490")
            else:
                self.add_choice_btn("⚡ Перейти к проверке главного реактора (Финал ветки)", self.start_biochem_finale, bg="#581c87")

            self.add_choice_btn("🔬 Посмотреть в микроскоп (Свободное наблюдение)", self.open_free_microscope, bg="#132236")

        self.add_choice_btn("🖥️ Открыть терминал BioGenio", self.focus_main_biogenio)
        self.add_choice_btn("💡 Щёлкнуть настольной лампой", self.toggle_desk_lamp)

    def trigger_random_power_minigame(self):
        roll = random.randint(1, 100)
        if roll <= 40:
            self.minigame_wires()
        elif roll <= 70:
            self.minigame_tesla()
        elif roll <= 90:
            self.minigame_lever()
        else:
            self.minigame_hack_vg()

    def power_restored_success(self, method_text):
        self.exit_fullscreen_minigame()
        self.set_mood_theme("lab")
        self.room_power_on = True
        self.render_office_canvas()
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            f"{method_text}\n— Отлично, свет снова есть! А теперь осмотрись в кабинете и загляни в микроскоп — у меня для тебя первое задание.",
            on_done=self.show_office_actions
        )

    def minigame_wires(self):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ ЭЛЕКТРОЩИТОК // СОЕДИНИТЕ ЦВЕТНЫЕ ПРОВОДА ]", fg="#fbbf24")

        cx = self.canvas_w // 2
        cy = self.canvas_h // 2
        self.canvas.create_rectangle(cx - 280, cy - 190, cx + 280, cy + 190, fill="#1e293b", outline="#fbbf24", width=2)
        self.canvas.create_text(cx, cy - 160, text="Кликните по левой клемме, затем по правой того же цвета", font=("Courier New", 11, "bold"), fill="white")

        colors = [("КРАСНЫЙ", "#ef4444"), ("СИНИЙ", "#3b82f6"), ("ЗЕЛЁНЫЙ", "#22c55e"), ("ЖЁЛТЫЙ", "#eab308")]
        left_order = colors[:]
        right_order = colors[:]
        random.shuffle(right_order)
        state = {"selected_left": None, "connected": set()}

        def redraw_wires():
            self.canvas.delete("wire_item")
            start_y = cy - 105
            for idx, (name, col) in enumerate(left_order):
                y = start_y + idx * 75
                outline = "white" if state["selected_left"] == name else col
                self.canvas.create_oval(cx - 215, y - 16, cx - 183, y + 16, fill=col, outline=outline, width=3, tags=("wire_item", f"L_{name}"))
                self.canvas.create_text(cx - 228, y, text=name, font=("Courier New", 9, "bold"), fill=col, anchor=E, tags="wire_item")
            for idx, (name, col) in enumerate(right_order):
                y = start_y + idx * 75
                self.canvas.create_oval(cx + 183, y - 16, cx + 215, y + 16, fill=col, outline=col, width=3, tags=("wire_item", f"R_{name}"))
                self.canvas.create_text(cx + 228, y, text=name, font=("Courier New", 9, "bold"), fill=col, anchor=W, tags="wire_item")
            for name, col in left_order:
                if name in state["connected"]:
                    l_idx = [i for i, c in enumerate(left_order) if c[0] == name][0]
                    r_idx = [i for i, c in enumerate(right_order) if c[0] == name][0]
                    self.canvas.create_line(cx - 199, start_y + l_idx * 75, cx + 199, start_y + r_idx * 75, fill=col, width=6, tags="wire_item")

        def on_click(event):
            tags = self.canvas.gettags("current") if self.canvas.find_withtag("current") else ()
            for name, _ in left_order:
                if f"L_{name}" in tags and name not in state["connected"]:
                    state["selected_left"] = name
                    redraw_wires()
                    return
            for name, _ in right_order:
                if f"R_{name}" in tags and state["selected_left"] == name:
                    state["connected"].add(name)
                    state["selected_left"] = None
                    redraw_wires()
                    if len(state["connected"]) == 4:
                        self.canvas.unbind("<Button-1>")
                        self.win.after(400, lambda: self.power_restored_success("Все 4 провода в щитке замкнуты! Лампы вспыхнули."))
                    return

        redraw_wires()
        self.canvas.bind("<Button-1>", on_click)

    def minigame_tesla(self):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ КАТУШКА ТЕСЛЫ // ЖМИТЕ «ПРОБЕЛ» ИЛИ КНОПКУ В ЦЕНТРЕ В ЗЕЛЁНОЙ ЗОНЕ ]", fg="#38bdf8")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        r = min(self.canvas_w, self.canvas_h) // 3
        self.canvas.create_arc(cx - r, cy - r, cx + r, cy + r, start=65, extent=50, style=ARC, outline="#22c55e", width=20)
        self.canvas.create_oval(cx - r, cy - r, cx + r, cy + r, outline="#38bdf8", width=3)

        tesla_state = {"angle": 0, "running": True}
        dot = self.canvas.create_oval(0, 0, 18, 18, fill="#fde047", outline="white", width=2)

        def spin():
            if not tesla_state["running"] or not self.win.winfo_exists():
                return
            tesla_state["angle"] = (tesla_state["angle"] + 7) % 360
            rad = math.radians(tesla_state["angle"])
            px, py = cx + r * math.cos(rad), cy - r * math.sin(rad)
            self.canvas.coords(dot, px - 10, py - 10, px + 10, py + 10)
            self.win.after(25, spin)

        def try_lock(event=None):
            if not tesla_state["running"]:
                return
            if 65 <= tesla_state["angle"] <= 115:
                tesla_state["running"] = False
                self.win.unbind("<space>")
                for w in self.canvas.winfo_children():
                    w.destroy()
                self.power_restored_success("Разряд катушки Теслы попал точно в резонанс! Питание восстановлено.")
            else:
                self.mg_status_lbl.config(text="[ МИМО! ЖМИТЕ «ПРОБЕЛ», КОГДА ИСКРА В ЗЕЛЁНОЙ ЗОНЕ ВВЕРХУ! ]", fg="#ff3333")

        # Крупная кнопка прямо в центре кольца + управление клавишей Пробел!
        zap_btn = Button(
            self.canvas,
            text="⚡ ПОДАТЬ РАЗРЯД\n[ ПРОБЕЛ ]",
            font=("Courier New", 13, "bold"),
            bg="#0c4a6e",
            fg="#e0f2fe",
            activebackground="#0284c7",
            activeforeground="white",
            bd=3,
            relief=RAISED,
            cursor="hand2",
            padx=18,
            pady=10,
            command=try_lock
        )
        zap_btn.place(relx=0.5, rely=0.5, anchor=CENTER)
        self.win.bind("<space>", try_lock)
        spin()

    def minigame_lever(self):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ ГЕНЕРАТОР // ЗАЖМИТЕ ЛКМ И ПОТЯНИТЕ РУБИЛЬНИК ВНИЗ ]", fg="#f97316")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        top_y, bot_y = cy - 130, cy + 110
        self.canvas.create_rectangle(cx - 120, cy - 180, cx + 120, cy + 180, fill="#1f2937", outline="#f97316", width=3)
        self.canvas.create_rectangle(cx - 10, top_y, cx + 10, bot_y + 30, fill="#090d16", outline="#475569", width=2)
        self.canvas.create_text(cx, cy - 155, text="ВЫКЛ", font=("Courier New", 12, "bold"), fill="#ef4444")
        self.canvas.create_text(cx, cy + 155, text="ВКЛ", font=("Courier New", 12, "bold"), fill="#22c55e")
        self.canvas.create_rectangle(cx - 60, top_y, cx + 60, top_y + 34, fill="#dc2626", outline="white", width=2, tags="lever")
        self.canvas.create_text(cx, top_y + 17, text="ТЯНИ ВНИЗ ▼", font=("Courier New", 10, "bold"), fill="white", tags="lever")

        def drag_lever(event):
            new_y = max(top_y, min(bot_y, event.y))
            self.canvas.coords("lever", cx - 60, new_y, cx + 60, new_y + 34)
            if new_y >= bot_y - 10:
                self.canvas.unbind("<B1-Motion>")
                self.power_restored_success("Тяжёлый рубильник с грохотом встал в нижнее положение! Свет вернулся.")

        self.canvas.bind("<B1-Motion>", drag_lever)

    def minigame_hack_vg(self):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ ПЕРЕХВАТ ПИТАНИЯ // ПОВТОРИТЕ СИГНАЛ СЕРВЕРА VG ]", fg="#a855f7")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        self.canvas.create_rectangle(cx - 360, cy - 200, cx + 360, cy + 200, fill="#090314", outline="#a855f7", width=3)
        self.canvas.create_text(cx, cy - 155, text="⚠️ ПЕРЕХВАТ ПОДСТАНЦИИ: Vigital Galaxy (VG)", font=("Courier New", 13, "bold"), fill="#e879f9")
        status_id = self.canvas.create_text(cx, cy - 115, text="Запомните последовательность сигналов терминала...", font=("Courier New", 11), fill="#38bdf8")

        panel = Frame(self.canvas, bg="#090314")
        panel.place(x=cx, y=cy + 25, anchor=CENTER)

        row1 = Frame(panel, bg="#090314")
        row1.pack(pady=6)
        row2 = Frame(panel, bg="#090314")
        row2.pack(pady=6)

        keys_order = ["V", "G", "Б.А.М.", "АЙК", "TehnoGenio", "ε"]
        btns = {}
        game_state = {"seq": [], "user_idx": 0, "can_click": False}

        def flash_button(key, duration=380):
            if key in btns and btns[key].winfo_exists():
                btns[key].config(bg="#e879f9", fg="#090314", relief=SUNKEN)
                self.win.after(duration, lambda k=key: btns[k].config(bg="#1e0b36", fg="#f3e8ff", relief=RAISED) if k in btns and btns[k].winfo_exists() else None)

        def play_sequence(step=0):
            if not self.win.winfo_exists():
                return
            if step == 0:
                game_state["can_click"] = False
                game_state["user_idx"] = 0
                self.canvas.itemconfig(status_id, text="👁️ ВНИМАНИЕ: СЧИТЫВАНИЕ СИГНАЛА VG...", fill="#fbbf24")
            if step < len(game_state["seq"]):
                k = game_state["seq"][step]
                flash_button(k, 380)
                self.win.after(560, play_sequence, step + 1)
            else:
                game_state["can_click"] = True
                self.canvas.itemconfig(status_id, text="▶ ВАШ ХОД: ПОВТОРИТЕ СИГНАЛ!", fill="#4ade80")

        def on_btn_press(key):
            if not game_state["can_click"]:
                return
            flash_button(key, 200)
            expected = game_state["seq"][game_state["user_idx"]]
            if key == expected:
                game_state["user_idx"] += 1
                if game_state["user_idx"] >= len(game_state["seq"]):
                    game_state["can_click"] = False
                    self.win.after(300, self._finish_vg_simon)
            else:
                game_state["can_click"] = False
                self.canvas.itemconfig(status_id, text="❌ ОШИБКА СИГНАЛА! ПЕРЕЗАПУСК ПЕРЕХВАТА...", fill="#ef4444")
                self.win.after(900, play_sequence, 0)

        # Верхний ряд: "V", "G", "Б.А.М.", "АЙК"
        for k in ["V", "G", "Б.А.М.", "АЙК"]:
            b = Button(
                row1, text=k, font=("Courier New", 13, "bold"),
                bg="#1e0b36", fg="#f3e8ff", activebackground="#a855f7", activeforeground="white",
                width=9, pady=12, bd=2, relief=RAISED, cursor="hand2",
                command=lambda key=k: on_btn_press(key)
            )
            b.pack(side=LEFT, padx=6)
            btns[k] = b

        # Нижний ряд: большая кнопка "TehnoGenio" и рядом "ε"
        b_tg = Button(
            row2, text="TehnoGenio", font=("Courier New", 15, "bold"),
            bg="#1e0b36", fg="#f3e8ff", activebackground="#a855f7", activeforeground="white",
            width=24, pady=12, bd=2, relief=RAISED, cursor="hand2",
            command=lambda: on_btn_press("TehnoGenio")
        )
        b_tg.pack(side=LEFT, padx=6)
        btns["TehnoGenio"] = b_tg

        b_eps = Button(
            row2, text="ε", font=("Courier New", 15, "bold"),
            bg="#1e0b36", fg="#f3e8ff", activebackground="#a855f7", activeforeground="white",
            width=6, pady=12, bd=2, relief=RAISED, cursor="hand2",
            command=lambda: on_btn_press("ε")
        )
        b_eps.pack(side=LEFT, padx=6)
        btns["ε"] = b_eps

        game_state["seq"] = [random.choice(keys_order) for _ in range(4)]
        self.win.after(600, play_sequence, 0)

    def _finish_vg_simon(self):
        for w in self.canvas.winfo_children():
            w.destroy()
        self.power_restored_success("Сигнал перехватчика VG (TehnoGenio / ε) успешно перехвачен! Питание БИОФАГ восстановлено.")

    def start_mission_1_briefing(self):
        if not self.room_power_on:
            showerror("Темно", "Сначала включите свет в кабинете!", parent=self.win)
            return
        # Если первая миссия уже выполнена — сразу открываем свободный режим микроскопа!
        if self.mission1_done:
            self.open_free_microscope()
            return

        self.type_dialogue(
            "yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8",
            "— Первое задание: выведи идеальный ген из бактерий штамма «Bacterio-Depison».\n"
            "Проведи испытание на сообразительность: возьми одну бактерию под контроль и собери 20 плазмид в чашке Петри, "
            "затем облучи их радиацией для ускоренной мутации, выбери лучший штамм, дай ему имя и расшифруй полученный белок!",
            on_done=lambda: self.add_choice_btn("🔬 Начать испытание в чашке Петри (Сбор 20 плазмид)", lambda: self.run_petri_mission(free_mode=False), bg="#143d26")
        )

    def open_free_microscope(self):
        """Свободный режим микроскопа после прохождения Миссии №1"""
        self.run_petri_mission(free_mode=True)

    def run_petri_mission(self, free_mode=False):
        """Чашка Петри на весь экран: сюжетный режим (20 плазмид -> радиация) или свободное наблюдение"""
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")

        strain_title = self.chosen_bacterium_name if (free_mode and self.chosen_bacterium_name) else "BACTERIO-DEPISON"
        self.lbl_location.config(text=f"МИКРОСКОП: ЧАШКА ПЕТРИ [ШТАММ: {strain_title.upper()}]")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        radius = min(self.canvas_w, self.canvas_h) // 2 - 22

        state = {
            "phase": "free" if free_mode else "collect",
            "score": 0,
            "player_x": cx, "player_y": cy,
            "target_x": cx, "target_y": cy,
            "bacteria": [], "plasmids": [],
            "running": True
        }

        palette = ["#fde047", "#38bdf8", "#f472b6", "#00ff55", "#a855f7"] if free_mode else ["#00ff55"]
        for idx in range(10):
            ang = random.uniform(0, 2 * math.pi)
            dist = random.uniform(25, radius - 35)
            state["bacteria"].append({
                "id": idx + 1,
                "x": cx + dist * math.cos(ang),
                "y": cy + dist * math.sin(ang),
                "angle": random.uniform(0, 2 * math.pi),
                "speed": random.uniform(1.8, 3.2),
                "color": random.choice(palette)
            })

        for _ in range(20):
            ang = random.uniform(0, 2 * math.pi)
            dist = random.uniform(20, radius - 25)
            state["plasmids"].append([cx + dist * math.cos(ang), cy + dist * math.sin(ang)])

        def exit_free_mode():
            state["running"] = False
            self.canvas.unbind("<Motion>")
            self.canvas.unbind("<Button-1>")
            for w in self.canvas.winfo_children():
                w.destroy()
            self.exit_fullscreen_minigame()
            self.lbl_location.config(text="ЛОКАЦИЯ: КАБИНЕТ БИОХИМИКА")
            self.render_office_canvas()
            self.type_dialogue(
                "none", "[ МИКРОСКОП ]", "#22d3ee",
                f"Вы отошли от окуляра микроскопа. Колония «{strain_title}» чувствует себя стабильно.",
                on_done=self.show_office_actions
            )

        if free_mode:
            self.mg_status_lbl.config(text=f"[ СВОБОДНОЕ НАБЛЮДЕНИЕ // СОБРАНО ПЛАЗМИД: 0 ]", fg="#22d3ee")
            finish_btn = Button(
                self.canvas, text="🚪 ЗАВЕРШИТЬ", font=("Courier New", 12, "bold"),
                bg="#0e7490", fg="white", activebackground="#0284c7", activeforeground="white",
                bd=3, relief=RAISED, cursor="hand2", padx=18, pady=8, command=exit_free_mode
            )
            finish_btn.place(relx=0.88, rely=0.88, anchor=CENTER)
        else:
            self.mg_status_lbl.config(text="[ ЭТАП 1: ВЕДИТЕ БАКТЕРИЮ МЫШКОЙ И СОБЕРИТЕ 20 ПЛАЗМИД (0/20) ]", fg="#00ff66")

        def on_mouse_move(event):
            state["target_x"] = event.x
            state["target_y"] = event.y

        def on_petri_click(event):
            if state["phase"] != "choose":
                return
            for b in state["bacteria"]:
                if math.hypot(event.x - b["x"], event.y - b["y"]) <= 22:
                    state["running"] = False
                    self.canvas.unbind("<Motion>")
                    self.canvas.unbind("<Button-1>")
                    self.exit_fullscreen_minigame()
                    self.name_mutated_bacterium(b["id"])
                    return

        self.canvas.bind("<Motion>", on_mouse_move)
        self.canvas.bind("<Button-1>", on_petri_click)

        def trigger_radiation():
            for w in self.canvas.winfo_children():
                w.destroy()
            state["phase"] = "irradiated"
            for w in self.mg_btn_box.winfo_children():
                w.destroy()
            self.mg_status_lbl.config(text="[ ☢️ РАДИАЦИОННОЕ ОБЛУЧЕНИЕ... УСКОРЕННЫЕ МУТАЦИИ! ]", fg="#fde047")
            mutated_colors = ["#fde047", "#38bdf8", "#f472b6", "#a855f7", "#fb923c"]
            for b in state["bacteria"]:
                b["speed"] *= 1.6
                b["color"] = random.choice(mutated_colors)

            def finish_rad():
                state["phase"] = "choose"
                for b in state["bacteria"]:
                    b["speed"] *= 0.45
                self.mg_status_lbl.config(text="[ ЭТАП 3: КЛИКНИТЕ ПО ЛЮБОЙ МУТИРОВАВШЕЙ БАКТЕРИИ, ЧТОБЫ ВЫБРАТЬ ЕЁ ]", fg="#38bdf8")

            self.win.after(1600, finish_rad)

        def update_petri():
            if not state["running"] or not self.win.winfo_exists():
                return

            self.canvas.delete("all")
            bg_petri = "#1a2e05" if state["phase"] == "irradiated" else "#020617"
            ring_col = "#fde047" if state["phase"] == "irradiated" else "#00ff66"
            self.canvas.create_oval(cx - radius, cy - radius, cx + radius, cy + radius, fill=bg_petri, outline=ring_col, width=4)

            for px, py in state["plasmids"]:
                self.canvas.create_oval(px - 6, py - 6, px + 6, py + 6, outline="#38bdf8", width=2)

            if state["phase"] in ("collect", "ready_rad", "free"):
                dx = state["target_x"] - state["player_x"]
                dy = state["target_y"] - state["player_y"]
                dist = math.hypot(dx, dy)
                if dist > 2:
                    nx = state["player_x"] + (dx / dist) * min(6.5, dist)
                    ny = state["player_y"] + (dy / dist) * min(6.5, dist)
                    if math.hypot(nx - cx, ny - cy) <= radius - 16:
                        state["player_x"], state["player_y"] = nx, ny

                remaining = []
                for px, py in state["plasmids"]:
                    if math.hypot(state["player_x"] - px, state["player_y"] - py) <= 18:
                        state["score"] += 1
                        if free_mode:
                            # В свободном режиме плазмиды спавнятся заново, чтобы можно было играть бесконечно
                            ang = random.uniform(0, 2 * math.pi)
                            d_new = random.uniform(20, radius - 25)
                            remaining.append([cx + d_new * math.cos(ang), cy + d_new * math.sin(ang)])
                    else:
                        remaining.append([px, py])
                state["plasmids"] = remaining

                if free_mode:
                    self.mg_status_lbl.config(text=f"[ СВОБОДНОЕ НАБЛЮДЕНИЕ // СОБРАНО ПЛАЗМИД: {state['score']} ]", fg="#22d3ee")
                elif state["phase"] == "collect":
                    self.mg_status_lbl.config(text=f"[ ЭТАП 1: СОБЕРИТЕ 20 ПЛАЗМИД ({state['score']}/20) ]", fg="#00ff66")
                    if state["score"] >= 20:
                        state["phase"] = "ready_rad"
                        self.mg_status_lbl.config(text="[ ВСЕ 20 ПЛАЗМИД СОБРАНЫ! НАЖМИТЕ КНОПКУ В ЦЕНТРЕ ЧАШКИ ]", fg="#fde047")
                        rad_btn = Button(
                            self.canvas,
                            text="☢️ ОБЛУЧИТЬ РАДИАЦИЕЙ\n(УСКОРИТЬ МУТАЦИИ)",
                            font=("Courier New", 14, "bold"),
                            bg="#854d0e",
                            fg="#fef08a",
                            activebackground="#ca8a04",
                            activeforeground="white",
                            bd=3,
                            relief=RAISED,
                            cursor="hand2",
                            padx=22,
                            pady=12,
                            command=trigger_radiation
                        )
                        rad_btn.place(relx=0.5, rely=0.5, anchor=CENTER)

                px, py = state["player_x"], state["player_y"]
                p_ang = math.atan2(dy, dx) if dist > 1 else 0
                p_tail_x = px - math.cos(p_ang) * 20
                p_tail_y = py - math.sin(p_ang) * 20
                self.canvas.create_oval(px - 8, py - 8, px + 8, py + 8, fill="#fde047", outline="white", width=2)
                self.canvas.create_line(px, py, p_tail_x, p_tail_y + random.randint(-3, 3), fill="#fde047", width=2)

            for b in state["bacteria"]:
                nx = b["x"] + math.cos(b["angle"]) * b["speed"]
                ny = b["y"] + math.sin(b["angle"]) * b["speed"]
                if math.hypot(nx - cx, ny - cy) >= (radius - 16):
                    ang_center = math.atan2(cy - b["y"], cx - b["x"])
                    b["angle"] = ang_center + random.uniform(-0.5, 0.5)
                else:
                    b["x"], b["y"] = nx, ny

                bx, by = b["x"], b["y"]
                ang = b["angle"]
                tail_x = bx - math.cos(ang) * 20
                tail_y = by - math.sin(ang) * 20
                self.canvas.create_oval(bx - 8, by - 8, bx + 8, by + 8, fill=b["color"], outline="white")
                self.canvas.create_line(bx, by, tail_x, tail_y + random.randint(-3, 3), fill=b["color"], width=2)

            self.win.after(30, update_petri)

        update_petri()

    def name_mutated_bacterium(self, bact_id):
        """Встроенный ввод имени мутировавшей бактерии прямо в интерфейсе новеллы (без зависаний askstring)"""
        self.render_office_canvas()
        self.clear_choices()
        self.set_speaker_badge("yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8")

        self.text_box.config(state=NORMAL)
        self.text_box.delete(1.0, END)
        self.text_box.insert(
            END,
            f"— Отличный выбор! Ты отобрал мутировавшую бактерию №{bact_id} из чашки Петри.\n"
            "Придумай название для этого нового штамма и впиши его в строку ниже:"
        )
        self.text_box.config(state=DISABLED)

        row = Frame(self.choices_frame, bg="#110000")
        row.pack(fill=X, pady=4)

        name_ent = Entry(row, font=("Courier New", 11, "bold"), bg="#220000", fg="white", insertbackground="white")
        name_ent.pack(side=LEFT, fill=X, expand=True, padx=(0, 8))
        name_ent.insert(0, f"Depison-M{bact_id}")
        name_ent.select_range(0, END)
        name_ent.focus_set()

        def confirm_strain_name():
            self.chosen_bacterium_name = (name_ent.get().strip() or f"Depison-M{bact_id}")

            # Генерируем валидную цепь иРНК (AUG + 3 случайных триплета + UAA)
            sample_codons = [
                ("GCU", "Ala (A)"), ("UUU", "Phe (F)"), ("GGU", "Gly (G)"),
                ("CAA", "Gln (Q)"), ("UGU", "Cys (C)"), ("UGG", "Trp (W)"),
                ("CAU", "His (H)"), ("GUU", "Val (V)"), ("AAA", "Lys (K)")
            ]
            chosen = random.sample(sample_codons, 3)
            self.generated_seq = "AUG" + "".join([item[0] for item in chosen]) + "UAA"
            self.expected_peptide_str = "Met (M) — " + " — ".join([item[1] for item in chosen])

            low_name = self.chosen_bacterium_name.lower()
            funny_words = ["пельмен", "борщ", "котлет", "бё", "бе", "шаурм", "сосиск", "пицц", "лох", "хер", "жоп", "банан", "плинтус"]
            if any(w in low_name for w in funny_words):
                reaction = (
                    f"— «{self.chosen_bacterium_name}»?! Ты серьёзно?! У меня сейчас глаз задёргается от таких научных терминов...\n"
                    f"— Ладно, чёрт с тобой, впишу в журнал как «{self.chosen_bacterium_name}». "
                )
            else:
                reaction = f"— Штамм «{self.chosen_bacterium_name}» звучит солидно! "

            self.type_dialogue(
                "yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8",
                f"{reaction}Секвенатор выдал его цепь иРНК: {self.generated_seq}\n"
                "Нажми кнопку ниже — я сам отправлю цепь в твой терминал BioGenio. Расшифруй белок, придумай ему название и впиши в поля!",
                on_done=self.show_peptide_submission_ui
            )

        name_ent.bind("<Return>", lambda e: confirm_strain_name())
        Button(
            row, text="✅ ЗАРЕГИСТРИРОВАТЬ ШТАММ", font=("Courier New", 10, "bold"),
            bg="#15803d", fg="white", cursor="hand2", padx=12, command=confirm_strain_name
        ).pack(side=RIGHT)

    def show_peptide_submission_ui(self):
        self.clear_choices()
        self.add_choice_btn("🖥️ Открыть BioGenio (цепь уже вставлена!)", self.copy_seq_and_open_biogenio, bg="#0c4a6e")

        form = Frame(self.choices_frame, bg="#0d1622")
        form.pack(fill=X, pady=4)

        Label(form, text="Аминокислоты (напр. M-G-V-A или Met - Gly - Val - Ala):", font=("Courier New", 9, "bold"), bg="#0d1622", fg="#e2f1f8").pack(anchor=W, pady=(2, 1))
        pep_ent = Entry(form, font=("Courier New", 11, "bold"), bg="#080e17", fg="#22d3ee", insertbackground="#22d3ee")
        pep_ent.pack(fill=X, pady=(0, 6))

        Label(form, text="Название нового белка:", font=("Courier New", 9, "bold"), bg="#0d1622", fg="#e2f1f8").pack(anchor=W, pady=(2, 1))
        prot_ent = Entry(form, font=("Courier New", 11, "bold"), bg="#080e17", fg="#22d3ee", insertbackground="#22d3ee")
        prot_ent.pack(fill=X, pady=(0, 8))

        def submit_report():
            raw_pep = pep_ent.get().strip().lower()
            prot_name = prot_ent.get().strip()

            # Извлекаем 3-буквенные ("met") и 1-буквенные ("m") коды из ожидаемого пептида
            parts = self.expected_peptide_str.split(" — ")
            three_letter = [p.split(" ")[0].lower() for p in parts]
            one_letter = [p.split("(")[1].replace(")", "").strip().lower() for p in parts]

            # Нормализуем ввод игрока (разбиваем по -, —, пробелам и запятым)
            tokens = [t for t in re.split(r'[\s\-—,;]+', raw_pep) if t]

            ok_three = all(code in raw_pep for code in three_letter)
            ok_one = (tokens == one_letter) or ("".join(tokens) == "".join(one_letter))

            if not (ok_three or ok_one):
                showerror(
                    "Неточный анализ",
                    f"Список аминокислот не совпадает с цепью!\n"
                    f"Можно ввести как 1-буквенный код (например: {'-'.join(one_letter).upper()}), так и строку из BioGenio.",
                    parent=self.win
                )
                return
            if not prot_name:
                showerror("Нет названия", "Придумайте название для открытого белка!", parent=self.win)
                return

            self.named_protein = prot_name
            self.mission1_done = True
            self.mission1_complete_scene()

        prot_ent.bind("<Return>", lambda e: submit_report())
        Button(
            form, text="✅ СДАТЬ ОТЧЁТ Ю.П.К.", font=("Courier New", 11, "bold"),
            bg="#15803d", fg="white", activebackground="#22c55e", activeforeground="white",
            cursor="hand2", pady=6, command=submit_report
        ).pack(fill=X, pady=2)

    def copy_seq_and_open_biogenio(self):
        """Подставляет цепь в BioGenio и выводит главное окно программы на передний план"""
        self.root.clipboard_clear()
        self.root.clipboard_append(self.generated_seq)
        if hasattr(self.app, "seq_ent"):
            self.app.seq_ent.delete(0, END)
            self.app.seq_ent.insert(0, self.generated_seq)
        self.app.notebook.select(1)
        # Опускаем окно новеллы на задний план и поднимаем BioGenio наверх
        self.win.lower()
        self.root.lift()
        self.root.focus_force()

    def mission1_complete_scene(self):
        self.lbl_location.config(text="ЛОКАЦИЯ: КАБИНЕТ БИОХИМИКА [МИССИЯ №1 ВЫПОЛНЕНА]")
        self.type_dialogue(
            "yupk", "[ШИФРОВКА] Ю.П.К.", "#4ade80",
            f"— Блестяще, {self.player_name}! Штамм «{self.chosen_bacterium_name}» и новый белок «{self.named_protein}» "
            "официально внесены в архив корпорации «БИОФАГ» под твоим именем! Ты отлично справился с первым испытанием.",
            on_done=lambda: self.add_choice_btn("Продолжить рабочий день", self.start_mission_2_branch, bg="#0e7490")
        )

    # =========================================================================
    # МИССИЯ №2: РАЗВИЛКА 50/50 (ЭС ДЕСЯТЬ И ЦЕПЬ ДНК 11 ЗВЕНЬЕВ / КАФЕ «АНТОНОВКА»)
    # =========================================================================

    def start_mission_2_branch(self):
        if random.random() < 0.50:
            self.second_task_type = "s10_dna"
            self._launch_s10_dna_quest()
        else:
            self.second_task_type = "yupk_cocoa"
            self._launch_yupk_cocoa_quest()

    def start_mission_3_branch(self):
        """Запускает ровно то задание, которого не было во второй миссии"""
        if self.second_task_type == "s10_dna":
            self._launch_yupk_cocoa_quest()
        else:
            self._launch_s10_dna_quest()

    def _launch_s10_dna_quest(self):
        self.type_dialogue(
            "s10", "[ШИФРОВКА] Эс десять", "#f472b6",
            f"— О, {self.player_name}, как приятно тебя видеть. Ты не видел Ю.П.К.?",
            on_done=lambda: self.add_choice_btn("«Привет, он только что был тут. А зачем?»", self.s10_dna_request)
        )

    def _launch_yupk_cocoa_quest(self):
        self.type_dialogue(
            "yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8",
            f"— Это прекрасно, что у тебя получается, {self.player_name}! "
            "Но было бы ещё круче, если бы ты зашёл в соседнее кафе и купил бы мне какао...",
            on_done=lambda: self.add_choice_btn("☕ Выйти из «БИОФАГ» и зайти в кафе напротив", self.enter_antonovka_cafe, bg="#4c1d95")
        )

    # --- ВЕТКА А (50%): ЭС ДЕСЯТЬ И 11 ЗВЕНЬЕВ ЦЕПИ ДНК ---
    def s10_dna_request(self):
        self.type_dialogue(
            "s10",
            "[ШИФРОВКА] Эс десять",
            "#f472b6",
            "— Ну ладно, ты же вроде тоже биохимик? Мне как раз нужна помощь биохимика! "
            "Главный проект теряет устойчивость. Вот тебе цепь ДНК, без нуклеотидов, заполни её!",
            on_done=lambda: self.add_choice_btn(
                "🧬 Открыть конструктор цепи ДНК (11 звеньев)",
                self.open_dna_11_builder,
                bg="#143d26"
            )
        )

    def open_dna_11_builder(self):
        """Полноэкранный конструктор из 11 пар нуклеотидов (скрытый выбор концовки!)"""
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.lbl_location.config(text="СИНТЕЗАТОР ДНК // ЗАПОЛНЕНИЕ ЦЕПИ (11 ПАР НУКЛЕОТИДОВ)")
        self.mg_status_lbl.config(text="[ КЛИКАЙТЕ ПО ПУСТЫМ ЗВЕНЬЯМ, ЧТОБЫ ВЫБРАТЬ ПАРУ НУКЛЕОТИДОВ ]", fg="#f472b6")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        slots = [None] * 11  # Возможные значения: "А=Т" или "Г≡Ц"
        options = ["А=Т", "Г≡Ц"]

        self.canvas.create_rectangle(cx - 430, cy - 170, cx + 430, cy + 170, fill="#080e17", outline="#f472b6", width=2)
        self.canvas.create_text(cx, cy - 135, text="КАРКАС ДВУХЦЕПОЧЕЧНОЙ ДНК (11 ПОЗИЦИЙ)", font=("Courier New", 13, "bold"), fill="#e2f1f8")
        # Верхняя и нижняя сахарофосфатные цепи
        self.canvas.create_line(cx - 390, cy - 65, cx + 390, cy - 65, fill="#38bdf8", width=4)
        self.canvas.create_line(cx - 390, cy + 65, cx + 390, cy + 65, fill="#38bdf8", width=4)

        slot_btns = []

        def check_all_filled():
            if all(s is not None for s in slots) and not self.canvas.find_withtag("submit_dna_btn"):
                done_btn = Button(
                    self.canvas,
                    text="✅ ПЕРЕДАТЬ ЦЕПЬ ЭС ДЕСЯТЬ",
                    font=("Courier New", 12, "bold"),
                    bg="#15803d",
                    fg="white",
                    activebackground="#22c55e",
                    activeforeground="white",
                    bd=3,
                    relief=RAISED,
                    cursor="hand2",
                    padx=20,
                    pady=8,
                    command=submit_dna_chain
                )
                done_btn.place(x=cx, y=cy + 125, anchor=CENTER)

        def toggle_slot(idx):
            cur = slots[idx]
            if cur is None:
                slots[idx] = "А=Т"
            elif cur == "А=Т":
                slots[idx] = "Г≡Ц"
            else:
                slots[idx] = "А=Т"

            val = slots[idx]
            bg_c = "#1e3a8a" if val == "А=Т" else "#581c87"
            fg_c = "#93c5fd" if val == "А=Т" else "#f0abfc"
            slot_btns[idx].config(text=f"{idx+1}\n{val}", bg=bg_c, fg=fg_c)
            check_all_filled()

        def submit_dna_chain():
            at_count = slots.count("А=Т")
            gc_count = slots.count("Г≡Ц")
            # Скрытый флаг: если Г≡Ц больше, плазмида стабилизируется; если А=Т больше — распадётся сама!
            self.hell_stabilized = (gc_count > at_count)
            if not self.mission2_done:
                self.mission2_done = True
            else:
                self.mission3_done = True

            for w in self.canvas.winfo_children():
                w.destroy()
            self.exit_fullscreen_minigame()
            self.render_office_canvas()

            self.type_dialogue(
                "s10",
                "[ШИФРОВКА] Эс десять",
                "#f472b6",
                f"— Спасибо, {self.player_name}! Выглядит очень аккуратно. "
                "Сейчас отнесу в главный зал и встрою в плазмиду — посмотрим, как она себя поведёт!",
                on_done=self.show_office_actions
            )

        start_x = cx - 350
        step_x = 70
        for i in range(11):
            bx = start_x + i * step_x
            b = Button(
                self.canvas, text=f"{i+1}\n[ ? ]", font=("Courier New", 10, "bold"),
                bg="#132236", fg="#94a3b8", width=6, height=4, bd=2, relief=RAISED,
                cursor="hand2", command=lambda idx=i: toggle_slot(idx)
            )
            b.place(x=bx, y=cy, anchor=CENTER)
            slot_btns.append(b)

    # --- ВЕТКА Б (50%): ФАСАД КАФЕ «АНТОНОВКА» -> ИНТЕРАКТИВНЫЙ ЗАЛ ---
    def enter_antonovka_cafe(self):
        self.lbl_location.config(text="ЛОКАЦИЯ: УЛИЦА НАПРОТИВ БИОФАГ — КАФЕ «АНТОНОВКА»")
        self.canvas.delete("all")

        facade_img = self.load_asset("anton.png", (self.canvas_w, self.canvas_h))
        if facade_img:
            self.canvas.create_image(0, 0, anchor=NW, image=facade_img)
        else:
            self.canvas.create_rectangle(0, 0, self.canvas_w, self.canvas_h, fill="#1e1b4b", outline="")
            self.canvas.create_rectangle(80, 70, self.canvas_w - 80, 130, fill="#3b0764", outline="#c084fc", width=3)
            self.canvas.create_text(self.canvas_w // 2, 100, text="Антоновка", font=("Courier New", 22, "bold"), fill="#e879f9")

        self.type_dialogue(
            "none",
            "[ ГОРОДСКАЯ УЛИЦА ]",
            "#c084fc",
            "Вы вышли из комплекса «БИОФАГ» и перешли дорогу. Прямо перед вами светилась неоновая вывеска «Антоновка».",
            on_done=lambda: self.add_choice_btn("🚪 Зайти внутрь кофейни", self.enter_antonovka_interior, bg="#4c1d95")
        )

    def enter_antonovka_interior(self):
        """Интерактивный зал кафе: можно кликать по канадцу за столиком и по Баристе за стойкой"""
        self.lbl_location.config(text="ЛОКАЦИЯ: КАФЕ «АНТОНОВКА» (КЛИКНИТЕ ПО ЛЮДЯМ В ЗАЛЕ)")
        self.render_cafe_interior()
        self.type_dialogue(
            "none",
            "[ КОФЕЙНЯ «АНТОНОВКА» ]",
            "#c084fc",
            "Внутри пахнет свежей выпечкой и горячим шоколадом. За столиком у окна сидит парень в клетчатой рубашке, а за барной стойкой залипает в телефон Бариста.\n"
            "[Подсказка: кликните по посетителю за столиком или по Баристе за стойкой]",
            on_done=self.show_cafe_choices
        )

    def render_cafe_interior(self):
        self.canvas.delete("all")
        w, h = self.canvas_w, self.canvas_h

        interior_img = self.load_asset("anton-canadian.png", (w, h))
        if interior_img:
            self.canvas.create_image(0, 0, anchor=NW, image=interior_img)
        else:
            self.canvas.create_rectangle(0, 0, w, h, fill="#271c19", outline="")
            self.canvas.create_text(w // 2, h // 2, text="[ ЗАЛ КАФЕ «АНТОНОВКА» ]", font=("Courier New", 14, "bold"), fill="#e879f9")

        # Кликабельная зона 1: Канадец в клеточку за столиком слева
        self.canvas.create_rectangle(int(w * 0.16), int(h * 0.42), int(w * 0.34), int(h * 0.88), fill="", outline="", tags="zone_canadian")
        # Кликабельная зона 2: Бариста за барной стойкой справа
        self.canvas.create_rectangle(int(w * 0.64), int(h * 0.32), int(w * 0.80), int(h * 0.65), fill="", outline="", tags="zone_barista")

        self.canvas.tag_bind("zone_canadian", "<Button-1>", lambda e: self.talk_to_canadian())
        self.canvas.tag_bind("zone_barista", "<Button-1>", lambda e: self.talk_to_barista())

        for tag in ("zone_canadian", "zone_barista"):
            self.canvas.tag_bind(tag, "<Enter>", lambda e: self.canvas.config(cursor="hand2"))
            self.canvas.tag_bind(tag, "<Leave>", lambda e: self.canvas.config(cursor=""))

    def show_cafe_choices(self):
        self.clear_choices()
        self.add_choice_btn("🍁 Подойти к парню в клетчатой рубашке", self.talk_to_canadian)
        self.add_choice_btn("☕ Подойти к Баристе и заказать какао для Ю.П.К.", self.talk_to_barista, bg="#4c1d95")

    def talk_to_canadian(self):
        self.type_dialogue(
            "canadian",
            "[ ПОСЕТИТЕЛЬ В КЛЕТОЧКУ ]",
            "#f87171",
            "— О, привет, приятель! *поправляет шапку с кленовым листом и отпивает кофе*\n"
            "— Не обращай внимания, я тут проездом из Монреаля. Сижу вот, смотрю на... что это вообще? Глухое здание напротив кафе... Ты же вроде оттуда?"
            "Странное местечко: окна без занавесок, а по ночам оттуда таким бирюзовым светом бьёт, будто вы там северное сияние в пробирке заперли, ха-ха!",
            on_done=self.show_cafe_choices
        )

    def talk_to_barista(self):
        self.type_dialogue(
            "barista",
            "[ БАРИСТА ]",
            "#c084fc",
            "— Сорри, сек! Ща досниму, у меня тут мега-вайбовый переход... *щёлкает экраном телефона, не поднимая глаз*\n"
            "— О, ты из этого вашего «Биофага» напротив? Опять какао для этого типа в сером пальто?",
            on_done=lambda: self.add_choice_btn(
                "«Да, один горячий какао для Ю.П.К., пожалуйста»",
                self.barista_cocoa_chat
            )
        )

    def barista_cocoa_chat(self):
        self.type_dialogue(
            "barista",
            "[ БАРИСТА ]",
            "#c084fc",
            "— Ща будет, ваще изи!\n"
            "— Держи свой какао, с тебя ноль, за счёт заведения!",
            on_done=lambda: self.add_choice_btn(
                "☕ Забрать какао и вернуться в лабораторию к Ю.П.К.",
                self.return_with_cocoa_to_yupk,
                bg="#143d26"
            )
        )

    def return_with_cocoa_to_yupk(self):
        if not self.mission2_done:
            self.mission2_done = True
        else:
            self.mission3_done = True

        self.lbl_location.config(text="ЛОКАЦИЯ: КАБИНЕТ БИОХИМИКА")
        self.render_office_canvas()

        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— О-о-о, горячий какао из «Антоновки»! Вот это сервис, спасибо огромное!\n"
            "— Как тебе бариста? Типичный блогер... И что он вообще с его изысканным вкусом в ней нашёл?.. "
            "Ладно, это не наше дело. Пора возвращаться к работе!",
            on_done=self.show_office_actions
        )
    # =========================================================================
    # МИССИЯ №4: СИНТЕЗ БЕЛКА КАРАСИН (ЦЕПОЧКА ИЗ 4 РАЗНЫХ МИНИ-ИГР ПОДРЯД)
    # =========================================================================
    def start_biochem_finale(self):
        """Завязка Миссии №4 в главном зале у кольцевой плазмиды"""
        self.lbl_location.config(text="ЛОКАЦИЯ: ГЛАВНЫЙ ЗАЛ БИОФАГ — РЕАКТОР ПЛАЗМИДЫ")
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()

        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            f"— Отличная работа в первой половине смены, {self.player_name}! "
            "Эс десять уже встроила твою цепь из 11 нуклеотидов в центральную кольцевую плазмиду.",
            on_done=lambda: self.add_choice_btn("Слушать Эс десять", self.karasin_s10_briefing)
        )

    def karasin_s10_briefing(self):
        self.type_dialogue(
            "s10",
            "[ШИФРОВКА] Эс десять",
            "#f472b6",
            "— Остался решающий шаг: нужно синтезировать вольфрамсодержащий металлопротеин «Карасин» и связать его с ДНК.\n"
            "Процесс идёт в 4 этапа: очистка ионов вольфрама, сборка активного центра с цистеином, термо-активация и стыковка с плазмидой. Начинаем!",
            on_done=lambda: self.add_choice_btn("☢️ Запустить Этап 1: Очистка вольфрама (W)", self.karasin_stage_1_tungsten, bg="#0e7490")
        )

    # --- МИНИ-ИГРА 1 из 4: Ловля 10 чистых ионов вольфрама (W) ---
    def karasin_stage_1_tungsten(self):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.lbl_location.config(text="СИНТЕЗ КАРАСИНА [ЭТАП 1/4: ОЧИСТКА ВОЛЬФРАМА W]")

        w, h = self.canvas_w, self.canvas_h
        state = {"score": 0, "catcher_x": w // 2, "items": [], "running": True, "tick": 0}
        self.mg_status_lbl.config(text="[ ЭТАП 1/4: ДВИГАЙТЕ ЛОВУШКУ МЫШКОЙ — ПОЙМАЙТЕ 10 ИОНОВ «W» (0/10) ]", fg="#fde047")

        def on_move(event):
            state["catcher_x"] = max(70, min(w - 70, event.x))

        self.canvas.bind("<Motion>", on_move)

        def loop_stage1():
            if not state["running"] or not self.win.winfo_exists():
                return
            state["tick"] += 1
            self.canvas.delete("all")

            # Рамка реактора
            self.canvas.create_rectangle(40, 20, w - 40, h - 20, outline="#22d3ee", width=2)

            # Спавн падающих атомов (W - золото, Pb/Hg - опасные примеси)
            if state["tick"] % 16 == 0:
                is_good = (random.random() < 0.65)
                state["items"].append({
                    "x": random.randint(80, w - 80),
                    "y": 35,
                    "vy": random.uniform(4.5, 7.5),
                    "good": is_good,
                    "label": "W" if is_good else random.choice(["Pb", "Hg"])
                })

            cx = state["catcher_x"]
            cy = h - 55
            # Магнитная ловушка игрока
            self.canvas.create_rectangle(cx - 55, cy - 12, cx + 55, cy + 12, fill="#0e7490", outline="#38bdf8", width=3)
            self.canvas.create_text(cx, cy, text="МАГНИТ [ W ]", font=("Courier New", 10, "bold"), fill="white")

            alive = []
            for it in state["items"]:
                it["y"] += it["vy"]
                ix, iy = it["x"], it["y"]
                col = "#fde047" if it["good"] else "#ef4444"
                self.canvas.create_oval(ix - 16, iy - 16, ix + 16, iy + 16, fill=col, outline="white", width=2)
                self.canvas.create_text(ix, iy, text=it["label"], font=("Courier New", 11, "bold"), fill="#090d16")

                if abs(ix - cx) <= 65 and abs(iy - cy) <= 24:
                    if it["good"]:
                        state["score"] += 1
                    else:
                        state["score"] = max(0, state["score"] - 2)
                elif iy < h - 25:
                    alive.append(it)

            state["items"] = alive
            self.mg_status_lbl.config(text=f"[ ЭТАП 1/4: ПОЙМАЙТЕ 10 ИОНОВ ВОЛЬФРАМА «W» ({state['score']}/10) | ИЗБЕГАЙТЕ Pb/Hg ]", fg="#fde047")

            if state["score"] >= 10:
                state["running"] = False
                self.canvas.unbind("<Motion>")
                self.win.after(300, self.karasin_stage_2_active_center)
                return

            self.win.after(28, loop_stage1)

        loop_stage1()

    # --- МИНИ-ИГРА 2 из 4: Сборка активного центра (W + 4 остатка Cys) ---
    def karasin_stage_2_active_center(self):
        self.canvas.delete("all")
        self.lbl_location.config(text="СИНТЕЗ КАРАСИНА [ЭТАП 2/4: КООРДИНАЦИОННЫЕ СВЯЗИ W — Cys]")
        self.mg_status_lbl.config(text="[ ЭТАП 2/4: КЛИКНИТЕ ПО ЯДРУ «W», А ЗАТЕМ ПО ВСЕМ 4 ОСТАТКАМ «Cys» ]", fg="#38bdf8")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        cys_coords = [
            (cx - 190, cy - 120),
            (cx + 190, cy - 120),
            (cx - 190, cy + 120),
            (cx + 190, cy + 120),
        ]
        state = {"w_selected": False, "linked": set()}

        def redraw_center():
            self.canvas.delete("all")
            self.canvas.create_text(cx, cy - 190, text="Соедините вольфрам (W) с 4 аминокислотными остатками цистеина (Cys)", font=("Courier New", 12, "bold"), fill="#e2f1f8")

            for idx, (px, py) in enumerate(cys_coords):
                if idx in state["linked"]:
                    self.canvas.create_line(cx, cy, px, py, fill="#fde047", width=5)
                col = "#22c55e" if idx in state["linked"] else "#3b82f6"
                self.canvas.create_oval(px - 34, py - 34, px + 34, py + 34, fill=col, outline="white", width=2, tags=f"cys_{idx}")
                self.canvas.create_text(px, py, text=f"Cys-{idx+1}", font=("Courier New", 11, "bold"), fill="white", tags=f"cys_{idx}")

            w_outline = "#22c55e" if state["w_selected"] else "white"
            self.canvas.create_oval(cx - 44, cy - 44, cx + 44, cy + 44, fill="#eab308", outline=w_outline, width=4, tags="core_w")
            self.canvas.create_text(cx, cy, text="W\n(Ядро)", font=("Courier New", 13, "bold"), fill="#090d16", tags="core_w")

        def on_click(event):
            tags = self.canvas.gettags("current") if self.canvas.find_withtag("current") else ()
            if "core_w" in tags:
                state["w_selected"] = True
                redraw_center()
                return
            for idx in range(4):
                if f"cys_{idx}" in tags and state["w_selected"]:
                    state["linked"].add(idx)
                    state["w_selected"] = False
                    redraw_center()
                    if len(state["linked"]) == 4:
                        self.canvas.unbind("<Button-1>")
                        self.win.after(450, self.karasin_stage_3_thermo)
                    return

        redraw_center()
        self.canvas.bind("<Button-1>", on_click)

    # --- МИНИ-ИГРА 3 из 4: Термо-активация (удержание 65°C – 75°C в течение 5 сек) ---
    def karasin_stage_3_thermo(self):
        self.canvas.delete("all")
        self.lbl_location.config(text="СИНТЕЗ КАРАСИНА [ЭТАП 3/4: ТЕРМО-АКТИВАЦИЯ ФОЛДИНГА]")
        self.mg_status_lbl.config(text="[ ЭТАП 3/4: УДЕРЖИВАЙТЕ ЛКМ ИЛИ «ПРОБЕЛ», ЧТОБЫ ДЕРЖАТЬ ШКАЛУ В ЗЕЛЁНОЙ ЗОНЕ 5 СЕК ]", fg="#4ade80")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        bar_h = 300
        top_y, bot_y = cy - bar_h // 2, cy + bar_h // 2

        state = {"temp": 25.0, "heating": False, "hold_ms": 0, "running": True}

        def heat_on(e=None):
            state["heating"] = True

        def heat_off(e=None):
            state["heating"] = False

        self.canvas.bind("<ButtonPress-1>", heat_on)
        self.canvas.bind("<ButtonRelease-1>", heat_off)
        self.win.bind("<KeyPress-space>", heat_on)
        self.win.bind("<KeyRelease-space>", heat_off)

        def loop_thermo():
            if not state["running"] or not self.win.winfo_exists():
                return

            if state["heating"]:
                state["temp"] = min(100.0, state["temp"] + 1.8)
            else:
                state["temp"] = max(0.0, state["temp"] - 1.3)

            in_zone = (60.0 <= state["temp"] <= 78.0)
            if in_zone:
                state["hold_ms"] += 30

            self.canvas.delete("all")
            self.canvas.create_text(cx, top_y - 45, text="ЗАЖМИТЕ ЛЕВУЮ КНОПКУ МЫШИ (ИЛИ ПРОБЕЛ) ДЛЯ НАГРЕВА", font=("Courier New", 12, "bold"), fill="#e2f1f8")

            # Корпус термошкалы
            self.canvas.create_rectangle(cx - 40, top_y, cx + 40, bot_y, fill="#080e17", outline="#38bdf8", width=3)
            # Зелёная зона 60..78%
            z_top = bot_y - (0.78 * bar_h)
            z_bot = bot_y - (0.60 * bar_h)
            self.canvas.create_rectangle(cx - 38, z_top, cx + 38, z_bot, fill="#14532d", outline="#22c55e", width=2)

            # Текущий уровень температуры
            cur_y = bot_y - ((state["temp"] / 100.0) * bar_h)
            ind_col = "#4ade80" if in_zone else "#f97316"
            self.canvas.create_rectangle(cx - 48, cur_y - 6, cx + 48, cur_y + 6, fill=ind_col, outline="white", width=2)

            sec_done = min(5.0, state["hold_ms"] / 1000.0)
            self.canvas.create_text(cx, bot_y + 35, text=f"СТАБИЛИЗАЦИЯ БЕЛКА: {sec_done:.1f} / 5.0 сек", font=("Courier New", 14, "bold"), fill="#4ade80" if in_zone else "#fbbf24")

            if state["hold_ms"] >= 5000:
                state["running"] = False
                self.canvas.unbind("<ButtonPress-1>")
                self.canvas.unbind("<ButtonRelease-1>")
                self.win.unbind("<KeyPress-space>")
                self.win.unbind("<KeyRelease-space>")
                self.win.after(400, self.karasin_stage_4_plasmid_dock)
                return

            self.win.after(30, loop_thermo)

        loop_thermo()

    # --- МИНИ-ИГРА 4 из 4: Интеграция 3 молекул Карасина в кольцевую плазмиду ---
    def karasin_stage_4_plasmid_dock(self):
        self.canvas.delete("all")
        self.lbl_location.config(text="СИНТЕЗ КАРАСИНА [ЭТАП 4/4: ИНТЕГРАЦИЯ В КОЛЬЦЕВУЮ ПЛАЗМИДУ]")
        self.mg_status_lbl.config(text="[ ЭТАП 4/4: ЖМИТЕ КЛИК ИЛИ «ПРОБЕЛ», ЧТОБЫ ВСТРОИТЬ 3 МОЛЕКУЛЫ КАРАСИНА В СЛОТЫ ПЛАЗМИДЫ ]", fg="#22d3ee")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2 - 20
        ring_r = 135
        state = {
            "angle": 0.0,
            "slots": [0.0, 120.0, 240.0],
            "filled": set(),
            "bullet_y": None,
            "running": True
        }

        def fire_molecule(e=None):
            if state["running"] and state["bullet_y"] is None and len(state["filled"]) < 3:
                state["bullet_y"] = cy + ring_r + 125

        self.canvas.bind("<Button-1>", fire_molecule)
        self.win.bind("<space>", fire_molecule)

        def loop_dock():
            if not state["running"] or not self.win.winfo_exists():
                return

            state["angle"] = (state["angle"] + 3.2) % 360
            self.canvas.delete("all")

            # Кольцевая плазмида
            self.canvas.create_oval(cx - ring_r, cy - ring_r, cx + ring_r, cy + ring_r, outline="#22d3ee", width=10)
            self.canvas.create_text(cx, cy, text=f"кДНК\n({len(state['filled'])}/3)", font=("Courier New", 15, "bold"), fill="#22d3ee")

            # 3 слота на вращающемся кольце
            for idx, base_deg in enumerate(state["slots"]):
                cur_deg = (base_deg + state["angle"]) % 360
                rad = math.radians(cur_deg)
                sx = cx + ring_r * math.cos(rad)
                sy = cy + ring_r * math.sin(rad)
                s_col = "#fde047" if idx in state["filled"] else "#080e17"
                s_out = "#fde047" if idx in state["filled"] else "#f472b6"
                self.canvas.create_oval(sx - 18, sy - 18, sx + 18, sy + 18, fill=s_col, outline=s_out, width=3)

            # Инжектор снизу
            inj_y = cy + ring_r + 125
            self.canvas.create_polygon(cx - 18, inj_y + 20, cx + 18, inj_y + 20, cx, inj_y - 10, fill="#fde047", outline="white")
            self.canvas.create_text(cx, inj_y + 38, text="ИНЖЕКТОР КАРАСИНА [ ЛКМ / ПРОБЕЛ ]", font=("Courier New", 10, "bold"), fill="#fde047")

            # Полёт выпущенной молекулы
            if state["bullet_y"] is not None:
                state["bullet_y"] -= 18
                by = state["bullet_y"]
                self.canvas.create_oval(cx - 11, by - 11, cx + 11, by + 11, fill="#fde047", outline="white", width=2)

                if abs(by - (cy + ring_r)) <= 16:
                    for idx, base_deg in enumerate(state["slots"]):
                        if idx in state["filled"]:
                            continue
                        cur_deg = (base_deg + state["angle"]) % 360
                        diff = abs(((cur_deg - 90 + 180) % 360) - 180)
                        if diff <= 24:
                            state["filled"].add(idx)
                            break
                    state["bullet_y"] = None
                elif by < cy - ring_r:
                    state["bullet_y"] = None

            if len(state["filled"]) >= 3:
                state["running"] = False
                self.canvas.unbind("<Button-1>")
                self.win.unbind("<space>")
                self.win.after(500, self.finish_karasin_synthesis)
                return

            self.win.after(28, loop_dock)

        loop_dock()

    def finish_karasin_synthesis(self):
        """Завершение синтеза Карасина и переход к развязке по скрытому выбору ДНК"""
        self.exit_fullscreen_minigame()
        self.lbl_location.config(text="ЛОКАЦИЯ: ГЛАВНЫЙ ЗАЛ БИОФАГ — РЕАКЦИЯ ЗАПУЩЕНА")
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()

        self.type_dialogue(
            "s10",
            "[ШИФРОВКА] Эс десять",
            "#f472b6",
            "— Все три молекулы Карасина встроились в активные сайты! Вольфрамовый контур замкнут, начинается реакция стабилизации кДНК...",
            on_done=lambda: self.add_choice_btn("Наблюдать за реакцией в центре зала", self.resolve_biochem_ending, bg="#581c87")
        )

    def resolve_biochem_ending(self):
        """Развязка ветки Биохимика в зависимости от того, каких пар (А=Т или Г≡Ц) было больше в 11 звеньях"""
        if self.hell_stabilized is False:
            # --- КОНЦОВКА №1 (ХОРОШАЯ / МИРНЫЙ РАСПАД: А=Т > Г≡Ц) ---
            self.type_dialogue(
                "yupk",
                "[ШИФРОВКА] Ю.П.К.",
                "#38bdf8",
                "— Погоди... Что происходит? Температура плавления цепи слишком низкая — водородные связи А=Т не выдерживают!\n"
                "— Кольцевая плазмида просто... распадается на безопасные фрагметы...\n"
                f"— Что ж, {self.player_name}... Как бы это помягче сказать... ТЫ ИСПРОРТИЛ ПРОЕКТ! ОХ! ВОН ИЗ ЛАБОРАТОРИИ!",
                on_done=lambda: self.add_choice_btn("Молча направиться к выходу из зала...", self.glutamine_rescue_scene, bg="#374151")
                )
        else:
            # --- КОНЦОВКА №2 (ТРИЛЛЕР / СТАБИЛИЗАЦИЯ H.E.L.L.-0: Г≡Ц > А=Т) ---
            self.set_mood_theme("alert")
            self.type_dialogue(
                "yupk",
                "[ШИФРОВКА] Ю.П.К.",
                "#ff2a2a",
                "— Тройные связи Г≡Ц удержали спираль! Вольфрамовый Карасин запустил автономный цикл...\n"
                f"— С-10, {self.player_name} у нас получилось! Плазмида в норме!",
                on_done=lambda: self.add_choice_btn("🚨 Продолжить (Ветка пробуждения H.E.L.L.-0)", self.show_office_actions, bg="#7f1d1d")
            )

    def glutamine_rescue_scene(self):
        """После увольнения из биохимиков игрока встречает Глутамин и предлагает выбор других отделов"""
        self.set_mood_theme("lab")
        self.type_dialogue(
            "glutamine",
            "[ШИФРОВКА] Глутамин",
            "#a78bfa",
            "— Полноте, друг мой, не принимайте гнев Ю.П.К. близко к сердцу — он просто слишком привязан к своему детищу. Зато беды удалось избежать.\n"
            "— В комплексе «БИОФАГ» ещё достаточно достойных поприщ. Куда направитесь теперь?",
            on_done=self.show_role_choices
        )
    # =========================================================================
    # СЕКРЕТНАЯ ВЕТКА: ПРОДАВЕЦ ПЛИНТУСА -> 10 УРОВНЕЙ -> КАНАДЕЦ -> КОЛЕСО ГЕНКОДА
    # =========================================================================
    def start_plinth_branch(self):
        self.lbl_location.config(text="ЛОКАЦИЯ: ГЛАВНЫЙ ЗАЛ БИОФАГ [ЗАКАЗ НА МОНТАЖ]")
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— Продавец плинтуса?! В секретной биохимической лаборатории?!\n"
            "— Хотя... постой. У нас вдоль восточной стены плазмидного зала как раз не хватает плинтуса, вечно пыль в кабели забивается. "
            "Установишь его прямо сейчас — заплачу тебе стартовый капитал в БиоРублях!",
            on_done=lambda: self.add_choice_btn("🔨 Приступить к установке плинтуса в главном зале", self.minigame_install_plinth, bg="#78350f")
        )

    def minigame_install_plinth(self):
        """Мини-игра: монтаж плинтуса вдоль стены лаборатории (забить 6 дюбелей)"""
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.lbl_location.config(text="МОНТАЖ ПЛИНТУСА // ЗАКРЕПИТЕ РЕЙКУ ВДОЛЬ СТЕНЫ")
        self.mg_status_lbl.config(text="[ КЛИКНИТЕ ПО ВСЕМ 6 ТОЧКАМ РАЗМЕТКИ, ЧТОБЫ ПРИКРУТИТЬ ПЛИНТУС ]", fg="#fbbf24")

        cy = self.canvas_h // 2
        w = self.canvas_w

        self.canvas.create_rectangle(60, cy - 140, w - 60, cy + 40, fill="#1e293b", outline="#475569", width=2)
        self.canvas.create_rectangle(60, cy + 40, w - 60, cy + 150, fill="#0f172a", outline="#334155", width=2)
        self.canvas.create_rectangle(80, cy + 12, w - 80, cy + 42, fill="#92400e", outline="#f59e0b", width=2)

        screws_done = set()
        num_screws = 6
        start_x = 150
        step_x = (w - 300) // (num_screws - 1)

        def draw_screws():
            self.canvas.delete("screw_item")
            for i in range(num_screws):
                sx = start_x + i * step_x
                sy = cy + 27
                if i in screws_done:
                    self.canvas.create_oval(sx - 10, sy - 10, sx + 10, sy + 10, fill="#22c55e", outline="white", width=2, tags="screw_item")
                    self.canvas.create_text(sx, sy, text="✓", font=("Courier New", 10, "bold"), fill="white", tags="screw_item")
                else:
                    self.canvas.create_oval(sx - 12, sy - 12, sx + 12, sy + 12, fill="#ef4444", outline="#fde047", width=2, tags=("screw_item", f"sc_{i}"))
                    self.canvas.create_text(sx, sy - 26, text="▼ КЛИК", font=("Courier New", 8, "bold"), fill="#fde047", tags="screw_item")

        def on_screw_click(event):
            tags = self.canvas.gettags("current") if self.canvas.find_withtag("current") else ()
            for i in range(num_screws):
                if f"sc_{i}" in tags and i not in screws_done:
                    screws_done.add(i)
                    draw_screws()
                    self.mg_status_lbl.config(text=f"[ ЗАКРУЧЕНО ДЮБЕЛЕЙ: {len(screws_done)} / {num_screws} ]", fg="#fbbf24")
                    if len(screws_done) == num_screws:
                        self.canvas.unbind("<Button-1>")
                        self.win.after(450, self.plinth_paid_and_exit)
                    return

        draw_screws()
        self.canvas.bind("<Button-1>", on_screw_click)

    def plinth_paid_and_exit(self):
        self.exit_fullscreen_minigame()
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()

        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#38bdf8",
            "— Идеально ровно! Ни единого зазора! Держи свои 500 БиоРублей наличными.\n"
            "— Удачи в твоём бизнесе, мастер!",
            on_done=lambda: self.add_choice_btn("🚪 Выйти из «БИОФАГ» на улицу к своему помещению", self.name_plinth_shop_scene, bg="#15803d")
        )

    def name_plinth_shop_scene(self):
        """Улица: игрок придумывает название своему магазину"""
        import time
        self.lbl_location.config(text="ЛОКАЦИЯ: ТОРГОВАЯ УЛИЦА НАПРОТИВ «АНТОНОВКИ»")
        self.canvas.delete("all")
        w, h = self.canvas_w, self.canvas_h

        self.canvas.create_rectangle(0, 0, w, h, fill="#0f172a", outline="")
        self.canvas.create_rectangle(45, 35, w - 45, h - 20, fill="#1e293b", outline="#f59e0b", width=3)
        self.canvas.create_rectangle(75, 55, w - 75, 110, fill="#090d16", outline="#38bdf8", width=2)
        self.canvas.create_text(w // 2, 82, text="[ МЕСТО ДЛЯ ВАШЕЙ ВЫВЕСКИ ]", font=("Courier New", 13, "bold"), fill="#64748b")
        self.canvas.create_rectangle(w // 2 - 45, 130, w // 2 + 45, h - 20, fill="#0f172a", outline="#94a3b8", width=2)

        self.clear_choices()
        self.set_speaker_badge("none", "[ СОБСТВЕННЫЙ БИЗНЕС ]", "#fbbf24")

        self.text_box.config(state=NORMAL)
        self.text_box.delete(1.0, END)
        self.text_box.insert(
            END,
            "Вы вышли на улицу со стартовым капиталом от Ю.П.К. (500 БиоРублей). Прямо через дорогу от кофейни «Антоновка» вас ждало собственное помещение!\n\n"
            "Как назвать магазин?"
        )
        self.text_box.config(state=DISABLED)

        row = Frame(self.choices_frame, bg="#0d1622")
        row.pack(fill=X, pady=6)

        shop_ent = Entry(row, font=("Courier New", 12, "bold"), bg="#080e17", fg="#fbbf24", insertbackground="#fbbf24")
        shop_ent.pack(side=LEFT, fill=X, expand=True, padx=(0, 8), ipady=4)
        shop_ent.insert(0, "Империя Плинтуса")
        shop_ent.select_range(0, END)
        shop_ent.focus_set()

        def open_shop_now(e=None):
            self.shop_name = shop_ent.get().strip() or "Империя Плинтуса"
            self.shop_money = 500
            self.shop_tier = 1
            self.last_wheel_spin_ts = 0.0
            self.shop_active = True
            self.start_shop_passive_income()
            self.enter_plinth_shop_tycoon()

        shop_ent.bind("<Return>", open_shop_now)
        Button(
            row, text="🏪 ПОВЕСИТЬ ВЫВЕСКУ И ОТКРЫТЬСЯ", font=("Courier New", 10, "bold"),
            bg="#15803d", fg="white", cursor="hand2", padx=12, pady=6, command=open_shop_now
        ).pack(side=RIGHT)

    def get_shop_tiers_data(self):
        """10 уровней эволюции напольных покрытий за БиоРубли (пассивный доход уменьшен в 10 раз!)"""
        return {
            1:  ("Пластиковый ПВХ-плинтус", 0, 8, 350),
            2:  ("Плинтус со скрытым кабель-каналом", 500, 18, 750),
            3:  ("Массивный дубовый плинтус XIX века", 1200, 35, 1400),
            4:  ("Влагостойкий био-плинтус для теплиц", 2500, 65, 2600),
            5:  ("Классический линолеум и ковролин", 4500, 110, 4500),
            6:  ("Премиальный ламинат 34-го класса", 8000, 180, 7500),
            7:  ("Антистатический наливной пол", 14000, 280, 12000),
            8:  ("Амортизирующий бесшумный пол", 22000, 420, 18000),
            9:  ("Терморегулируемый пол с подогревом", 35000, 650, 26000),
            10: ("Умные био-полы с АВТО-ПОДСВЕТКОЙ при наступании", 50000, 1000, 40000),
        }

    def serve_shop_customer(self):
        """VIP-клиент приходит со своим уникальным мини-испытанием!"""
        tiers = self.get_shop_tiers_data()
        _, _, _, profit = tiers[self.shop_tier]

        vip_quests = [
            ("la", "[ШИФРОВКА] Л.А.", "#4ade80",
             "— В моей оранжерее гигантских кабачков нестандартные углы! Отрежешь рейку строго по разметке — заплачу сполна!",
             lambda: self._vip_mg_saw_cut(profit, "la", "[ШИФРОВКА] Л.А.", "#4ade80", "— Идеальный срез! Ни миллиметра в сторону!")),
            ("barista", "[ БАРИСТА ]", "#c084fc",
             "— Хай! Мне для нового тренда в «Антоновке» нужен чисто фиолетовый вайб! Поймай 5 фиолетовых образцов на витрине!",
             lambda: self._vip_mg_neon_pick(profit, "barista", "[ БАРИСТА ]", "#c084fc", "— Вау, цвет просто имба! Перевожу БиоРубли!")),
            ("glutamine", "[ШИФРОВКА] Глутамин", "#a78bfa",
             "— Сударь, благородный дуб не терпит пыли! Отполируйте сии доски до зеркального блеска XIX века!",
             lambda: self._vip_mg_polish_wood(profit, "glutamine", "[ШИФРОВКА] Глутамин", "#a78bfa", "— Безупречный лоск! Достойно аристократа!")),
            ("s10", "[ШИФРОВКА] Эс десять", "#f472b6",
             "— В лаборатории плитки уложили вразнобой! Выровняй узор на всех 9 секциях, чтобы не сбивать лазерные датчики!",
             lambda: self._vip_mg_rotate_tiles(profit, "s10", "[ШИФРОВКА] Эс десять", "#f472b6", "— Геометрия идеальна! Ю.П.К. уже подписал чек!")),
            ("yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8",
             "— В главном зале плитка пошла волнами! Выровняй все 9 модулей в единый контур — оплачу по VIP-тарифу!",
             lambda: self._vip_mg_rotate_tiles(profit, "yupk", "[ШИФРОВКА] Ю.П.К.", "#38bdf8", "— Вот теперь другое дело! Держи оплату в БиоРублях!")),
        ]

        sp_key, sp_title, sp_col, intro_line, start_mg_fn = random.choice(vip_quests)
        self.type_dialogue(
            sp_key, sp_title, sp_col,
            intro_line,
            on_done=lambda: self.add_choice_btn(f"🛠️ Выполнить спецзаказ (+{profit} Б₽)", start_mg_fn, bg="#143d26")
        )

    def _finish_vip_minigame(self, profit, sp_key, sp_title, sp_col, outro_line):
        self.canvas.unbind("<Button-1>")
        self.canvas.unbind("<B1-Motion>")
        self.canvas.unbind("<Motion>")
        for w in self.canvas.winfo_children():
            w.destroy()
        self.exit_fullscreen_minigame()
        self.shop_money += profit
        self.type_dialogue(
            sp_key, sp_title, sp_col,
            f"{outro_line}\n\n[ + {profit} БиоРублей (Б₽) зачислено в кассу «{self.shop_name}»! ]",
            on_done=self.enter_plinth_shop_tycoon
        )

    # --- VIP МИНИ-ИГРА 1: Распил рейки по разметке (Л.А.) ---
    def _vip_mg_saw_cut(self, profit, sp_key, sp_title, sp_col, outro_line):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ СПЕЦЗАКАЗ Л.А.: ЗАЖМИТЕ ЛКМ И ПРОВЕДИТЕ ПИЛУ ВДОЛЬ ПУНКТИРА СЛЕВА НАПРАВО ]", fg="#4ade80")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        x_start, x_end = cx - 280, cx + 280
        self.canvas.create_rectangle(x_start - 30, cy - 70, x_end + 30, cy + 70, fill="#78350f", outline="#f59e0b", width=3)
        self.canvas.create_line(x_start, cy, x_end, cy, fill="#fde047", width=4, dash=(10, 6))
        self.canvas.create_oval(x_start - 12, cy - 12, x_start + 12, cy + 12, fill="#22c55e", outline="white")
        self.canvas.create_text(x_start, cy - 28, text="СТАРТ", font=("Courier New", 9, "bold"), fill="#4ade80")
        self.canvas.create_oval(x_end - 12, cy - 12, x_end + 12, cy + 12, fill="#ef4444", outline="white")
        self.canvas.create_text(x_end, cy - 28, text="ФИНИШ", font=("Courier New", 9, "bold"), fill="#f87171")

        state = {"progress_x": x_start, "done": False}

        def on_saw(event):
            if state["done"]:
                return
            if abs(event.y - cy) <= 28 and abs(event.x - state["progress_x"]) <= 45:
                if event.x > state["progress_x"]:
                    self.canvas.create_line(state["progress_x"], cy, event.x, cy, fill="#38bdf8", width=6)
                    state["progress_x"] = event.x
                if state["progress_x"] >= x_end - 10:
                    state["done"] = True
                    self.win.after(300, lambda: self._finish_vip_minigame(profit, sp_key, sp_title, sp_col, outro_line))

        self.canvas.bind("<B1-Motion>", on_saw)

    # --- VIP МИНИ-ИГРА 2: Поймать 5 фиолетовых образцов (Бариста) ---
    def _vip_mg_neon_pick(self, profit, sp_key, sp_title, sp_col, outro_line):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ СПЕЦЗАКАЗ БАРИСТЫ: ПОЙМАЙТЕ 5 ФИОЛЕТОВЫХ ОБРАЗЦОВ (0/5) ]", fg="#c084fc")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        state = {"hits": 0, "running": True}
        palette = ["#a855f7", "#ef4444", "#3b82f6", "#22c55e", "#eab308"]

        def refresh_grid():
            if not state["running"] or not self.win.winfo_exists():
                return
            self.canvas.delete("all")
            self.canvas.create_text(cx, cy - 165, text="КЛИКАЙТЕ ТОЛЬКО ПО ЯРКО-ФИОЛЕТОВЫМ ПЛИТКАМ!", font=("Courier New", 13, "bold"), fill="#e879f9")
            purple_idx = random.randint(0, 8)
            for idx in range(9):
                r, c = idx // 3, idx % 3
                x0 = cx - 180 + c * 125
                y0 = cy - 120 + r * 95
                is_purple = (idx == purple_idx)
                col = "#a855f7" if is_purple else random.choice(palette[1:])
                tag = "good_tile" if is_purple else "bad_tile"
                self.canvas.create_rectangle(x0, y0, x0 + 110, y0 + 80, fill=col, outline="white", width=2, tags=tag)
            self.win.after(850, refresh_grid)

        def on_tile_click(event):
            if not state["running"]:
                return
            tags = self.canvas.gettags("current") if self.canvas.find_withtag("current") else ()
            if "good_tile" in tags:
                state["hits"] += 1
                self.mg_status_lbl.config(text=f"[ СПЕЦЗАКАЗ БАРИСТЫ: ПОЙМАНО ФИОЛЕТОВЫХ ОБРАЗЦОВ ({state['hits']}/5) ]", fg="#c084fc")
                if state["hits"] >= 5:
                    state["running"] = False
                    self.win.after(250, lambda: self._finish_vip_minigame(profit, sp_key, sp_title, sp_col, outro_line))
                else:
                    refresh_grid()

        self.canvas.bind("<Button-1>", on_tile_click)
        refresh_grid()

    # --- VIP МИНИ-ИГРА 3: Полировка дуба от пыли (Глутамин) ---
    def _vip_mg_polish_wood(self, profit, sp_key, sp_title, sp_col, outro_line):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ СПЕЦЗАКАЗ ГЛУТАМИНА: ВОДИТЕ КУРСОРОМ ПО ПЯТНАМ ПЫЛИ, ЧТОБЫ ОТПОЛИРОВАТЬ ДУБ ]", fg="#a78bfa")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        self.canvas.create_rectangle(cx - 320, cy - 160, cx + 320, cy + 160, fill="#78350f", outline="#d97706", width=4)
        self.canvas.create_text(cx, cy - 185, text="ПРОТРИТЕ ВСЕ 6 ПЯТЕН ДО БЛЕСКА!", font=("Courier New", 13, "bold"), fill="#fef08a")

        spots = []
        for i in range(6):
            sx = cx - 220 + (i % 3) * 220
            sy = cy - 70 + (i // 3) * 140
            sid = self.canvas.create_oval(sx - 35, sy - 35, sx + 35, sy + 35, fill="#475569", outline="#94a3b8", width=2)
            spots.append({"id": sid, "x": sx, "y": sy, "hp": 12, "clean": False})

        def on_polish(event):
            cleaned = 0
            for sp in spots:
                if sp["clean"]:
                    cleaned += 1
                    continue
                if math.hypot(event.x - sp["x"], event.y - sp["y"]) <= 40:
                    sp["hp"] -= 1
                    if sp["hp"] <= 0:
                        sp["clean"] = True
                        cleaned += 1
                        self.canvas.itemconfig(sp["id"], fill="#fbbf24", outline="white")
            if cleaned >= len(spots):
                self.canvas.unbind("<Motion>")
                self.win.after(300, lambda: self._finish_vip_minigame(profit, sp_key, sp_title, sp_col, outro_line))

        self.canvas.bind("<Motion>", on_polish)

    # --- VIP МИНИ-ИГРА 4: Выровнять узор 9 плиток (Эс десять / Ю.П.К.) -
    def _vip_mg_rotate_tiles(self, profit, sp_key, sp_title, sp_col, outro_line):
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.mg_status_lbl.config(text="[ ВЫРОВНЯЙТЕ ВСЕ 9 ПЛИТОК УЗОРОМ ВВЕРХ (▲) КЛИКАМИ МЫШИ ]", fg="#38bdf8")

        cx, cy = self.canvas_w // 2, self.canvas_h // 2
        angles = [random.choice([90, 180, 270]) for _ in range(9)]
        arrows = {0: "▲", 90: "▶", 180: "▼", 270: "◀"}

        def draw_tiles():
            self.canvas.delete("all")
            self.canvas.create_text(cx, cy - 185, text="КЛИКАЙТЕ ПО ПЛИТКАМ, ЧТОБЫ ВСЕ СТРЕЛКИ СМОТРЕЛИ ВВЕРХ (▲)", font=("Courier New", 12, "bold"), fill="#e2f1f8")
            for idx, ang in enumerate(angles):
                r, c = idx // 3, idx % 3
                x0 = cx - 165 + c * 115
                y0 = cy - 140 + r * 105
                ok = (ang == 0)
                col = "#15803d" if ok else "#1e293b"
                out = "#4ade80" if ok else "#38bdf8"
                self.canvas.create_rectangle(x0, y0, x0 + 100, y0 + 90, fill=col, outline=out, width=3, tags=f"rot_{idx}")
                self.canvas.create_text(x0 + 50, y0 + 45, text=arrows[ang], font=("Courier New", 24, "bold"), fill="white", tags=f"rot_{idx}")

        def on_rot_click(event):
            tags = self.canvas.gettags("current") if self.canvas.find_withtag("current") else ()
            for idx in range(9):
                if f"rot_{idx}" in tags:
                    angles[idx] = (angles[idx] + 90) % 360
                    draw_tiles()
                    if all(a == 0 for a in angles):
                        self.canvas.unbind("<Button-1>")
                        self.win.after(300, lambda: self._finish_vip_minigame(profit, sp_key, sp_title, sp_col, outro_line))
                    return

        draw_tiles()
        self.canvas.bind("<Button-1>", on_rot_click)

    def resolve_canadian_gamble(self):
        # Шанс выигрыша повышен до 65%!
        if random.random() < 0.65:
            bonus = max(100, int(self.shop_money * 0.10))
            self.shop_money += bonus
            self.type_dialogue(
                "canadian",
                "[ КАНАДЕЦ В КЛЕТОЧКУ ]",
                "#4ade80",
                f"— Чистая работа, приятель! Контейнеры замурованы под плинтусом, ни один датчик не пискнул!\n"
                f"— Как и договаривались, вот твои +10% сверху (+{bonus} Б₽). Теперь в кассе: {self.shop_money} Б₽!",
                on_done=self.enter_plinth_shop_tycoon
            )
        else:
            self.shop_active = False
            self.set_mood_theme("alert")
            self.lbl_location.config(text="КОНЦОВКА: ИЗОЛЯТОР ОСОБОГО РЕЖИМА РФ")
            self.canvas.delete("all")
            w, h = self.canvas_w, self.canvas_h
            self.canvas.create_rectangle(0, 0, w, h, fill="#090a0f", outline="")
            for bx in range(40, w - 30, 45):
                self.canvas.create_rectangle(bx, 10, bx + 10, h - 10, fill="#475569", outline="#1e293b")
            self.canvas.create_text(w // 2, h // 2, text="⚖️ ПРИГОВОР ПРИВЕДЁН В ИСПОЛНЕНИЕ", font=("Courier New", 15, "bold"), fill="#ff2a2a")

            self.type_dialogue(
                "none",
                "[ ПРАВООХРАНИТЕЛЬНЫЕ ОРГАНЫ РФ ]",
                "#ff2a2a",
                f"Датчики радиационно-биологического контроля зафиксировали утечку опасных биоотходов прямо из-под плинтуса магазина «{self.shop_name}»!\n"
                "Магазин опечатан, лицензия аннулирована. За незаконное захоронение особо опасных биоматериалов вы отправляетесь "
                "отбывать наказание в тюрьму под стражей Российской Федерации.\n\n"
                "[ ПЛОХАЯ КОНЦОВКА ВЕТКИ «ПРОДАВЕЦ ПЛИНТУСА» ]",
                on_done=lambda: self.add_choice_btn("🔄 Начать заново в главном зале «БИОФАГ»", self.restart_from_prison, bg="#374151")
            )

    def start_shop_passive_income(self):
        def tick_income():
            if not getattr(self, "shop_active", False) or not self.win.winfo_exists():
                return
            tiers = self.get_shop_tiers_data()
            t_name, _, passive_rate, _ = tiers[self.shop_tier]
            self.shop_money += passive_rate
            self.lbl_location.config(
                text=f"МАГАЗИН «{self.shop_name.upper()}» | КАССА: {self.shop_money} Б₽ (+{passive_rate} Б₽/сек) | УР. {self.shop_tier}/10: {t_name}"
            )
            self.win.after(1000, tick_income)

        self.win.after(1000, tick_income)

    def enter_plinth_shop_tycoon(self):
        tiers = self.get_shop_tiers_data()
        t_name, _, passive_rate, _ = tiers[self.shop_tier]
        self.lbl_location.config(
            text=f"МАГАЗИН «{self.shop_name.upper()}» | КАССА: {self.shop_money} Б₽ (+{passive_rate} Б₽/сек) | УР. {self.shop_tier}/10: {t_name}"
        )
        self.render_shop_exterior_and_floor()

        if self.shop_tier < 10:
            next_name, next_cost, _, _ = tiers[self.shop_tier + 1]
            msg = (
                f"Магазин «{self.shop_name}» открыт! На стене висит Колесо генкода (перезарядка 10 мин).\n"
                f"Текущая технология (Уровень {self.shop_tier}/10): «{t_name}» (+{passive_rate} Б₽/сек).\n"
                f"Следующий шаг эволюции: «{next_name}» ({next_cost} Б₽)."
            )
        else:
            msg = (
                f"УРОВЕНЬ 10/10 ДОСТИГНУТ! В «{self.shop_name}» созданы легендарные био-полы с авто-подсветкой при наступании!\n"
                "Можете испытать сенсорный пол или подписать контракт века с «БИОФАГ»!"
            )

        self.type_dialogue("none", f"[ МАГАЗИН «{self.shop_name}» ]", "#fbbf24", msg, on_done=self.show_shop_actions)

    def render_shop_exterior_and_floor(self):
        self.canvas.delete("all")
        w, h = self.canvas_w, self.canvas_h

        self.canvas.create_rectangle(0, 0, w, h, fill="#0b1120", outline="")
        self.canvas.create_rectangle(25, 16, w - 25, h - 14, fill="#1e293b", outline="#fbbf24", width=3)

        sign_col = "#22d3ee" if self.shop_tier == 10 else ("#a855f7" if self.shop_tier >= 6 else "#fbbf24")
        self.canvas.create_rectangle(45, 26, w - 45, 72, fill="#060b14", outline=sign_col, width=3)
        self.canvas.create_text(w // 2, 49, text=f"★ {self.shop_name.upper()} ★", font=("Courier New", 15, "bold"), fill=sign_col)

        # Мини-колесо генкода на стене слева (кликабельное!)
        wx, wy, wr = 95, 155, 46
        self.canvas.create_oval(wx - wr, wy - wr, wx + wr, wy + wr, fill="#0f172a", outline="#22d3ee", width=3, tags="wall_wheel")
        self.canvas.create_arc(wx - wr, wy - wr, wx + wr, wy + wr, start=0, extent=90, fill="#7bb6d9", outline="#111", tags="wall_wheel")
        self.canvas.create_arc(wx - wr, wy - wr, wx + wr, wy + wr, start=90, extent=90, fill="#8ec685", outline="#111", tags="wall_wheel")
        self.canvas.create_arc(wx - wr, wy - wr, wx + wr, wy + wr, start=180, extent=90, fill="#f2e86d", outline="#111", tags="wall_wheel")
        self.canvas.create_arc(wx - wr, wy - wr, wx + wr, wy + wr, start=270, extent=90, fill="#e07a9a", outline="#111", tags="wall_wheel")
        self.canvas.create_oval(wx - 12, wy - 12, wx + 12, wy + 12, fill="white", outline="#cc2222", width=2, tags="wall_wheel")
        self.canvas.create_text(wx, wy, text="5'", font=("Arial", 8, "bold"), fill="#cc2222", tags="wall_wheel")
        self.canvas.create_text(wx, wy + wr + 14, text="🎡 КОЛЕСО\nГЕНКОДА", font=("Courier New", 8, "bold"), fill="#22d3ee", justify=CENTER, tags="wall_wheel")
        self.canvas.tag_bind("wall_wheel", "<Button-1>", lambda e: self.spin_shop_codon_wheel())
        self.canvas.tag_bind("wall_wheel", "<Enter>", lambda e: self.canvas.config(cursor="hand2"))
        self.canvas.tag_bind("wall_wheel", "<Leave>", lambda e: self.canvas.config(cursor=""))

        # Витрина справа от колеса
        t_name = self.get_shop_tiers_data()[self.shop_tier][0]
        vx1, vx2 = 165, w - 45
        if self.shop_tier <= 4:
            self.canvas.create_rectangle(vx1, 120, vx2, 165, fill="#92400e", outline="#f59e0b", width=2)
            self.canvas.create_text((vx1 + vx2) // 2, 142, text=f"УР. {self.shop_tier}: {t_name}", font=("Courier New", 9, "bold"), fill="white")
        elif self.shop_tier <= 9:
            for row_i in range(3):
                y0 = 102 + row_i * 26
                self.canvas.create_rectangle(vx1, y0, vx2, y0 + 22, fill="#78350f" if row_i % 2 == 0 else "#92400e", outline="#d97706")
            self.canvas.create_text((vx1 + vx2) // 2, 141, text=f"УР. {self.shop_tier}: {t_name}", font=("Courier New", 9, "bold"), fill="#fef08a")
        else:
            cols, rows = 6, 3
            pw = (vx2 - vx1) // cols
            ph = 30
            neon_palette = ["#22d3ee", "#38bdf8", "#a855f7", "#4ade80", "#f472b6"]
            for r in range(rows):
                for c in range(cols):
                    x0 = vx1 + c * pw
                    y0 = 100 + r * ph
                    col = random.choice(neon_palette) if (r + c) % 2 == 0 else "#0f172a"
                    self.canvas.create_rectangle(x0, y0, x0 + pw - 2, y0 + ph - 2, fill=col, outline="#22d3ee")
            self.canvas.create_text((vx1 + vx2) // 2, 206, text="УР. 10: АВТО-ПОДСВЕТКА ПРИ НАСТУПАНИИ", font=("Courier New", 8, "bold"), fill="#22d3ee")

    def show_shop_actions(self):
        import time
        self.clear_choices()
        tiers = self.get_shop_tiers_data()
        _, _, _, sale_bonus = tiers[self.shop_tier]

        self.add_choice_btn(f"🛎️ Обслужить VIP-покупателя (+{sale_bonus} Б₽)", self.serve_shop_customer, bg="#143d26")

        elapsed = time.time() - getattr(self, "last_wheel_spin_ts", 0.0)
        if elapsed >= 600:
            self.add_choice_btn("🎡 Крутануть Колесо генкода на стене (Готово!)", self.spin_shop_codon_wheel, bg="#0c4a6e")
        else:
            rem = int(600 - elapsed)
            mins, secs = rem // 60, rem % 60
            self.add_choice_btn(f"⏳ Колесо генкода перезаряжается ({mins} мин. {secs} сек.)", self.spin_shop_codon_wheel, bg="#1f2937")

        if self.shop_tier < 10:
            next_tier = self.shop_tier + 1
            next_name, next_cost, _, _ = tiers[next_tier]
            self.add_choice_btn(
                f"⬆️ Эволюция → Ур. {next_tier}: {next_name} ({next_cost} Б₽)",
                lambda nt=next_tier, nc=next_cost: self.upgrade_shop_tier(nt, nc),
                bg="#6b21a8"
            )
        else:
            self.add_choice_btn("👣 Походить по сенсорному полу (Тест авто-подсветки)", self.test_interactive_led_floor, bg="#0e7490")
            self.add_choice_btn("🏆 Подписать контракт века с «БИОФАГ» (Финал магната)", self.plinth_tycoon_finale, bg="#854d0e")

        if self.shop_tier >= 3:
            self.add_choice_btn("🍁 [ТАЙНАЯ СДЕЛКА] Захоронение биоотходов для канадца (50/50)", self.start_canadian_secret_branch, bg="#7f1d1d")

    def spin_shop_codon_wheel(self):
        """Колесо генкода на стене: сбалансированные проценты (×0.1) и перезарядка 10 минут"""
        import time
        elapsed = time.time() - getattr(self, "last_wheel_spin_ts", 0.0)
        if elapsed < 600:
            rem = int(600 - elapsed)
            mins, secs = rem // 60, rem % 60
            showerror(
                "Колесо генкода перезаряжается",
                f"Ферментный барабан ещё не остыл!\nСледующий запуск будет доступен через {mins} мин. {secs} сек.",
                parent=self.win
            )
            return

        self.last_wheel_spin_ts = time.time()

        codons_64 = [
            ("AUG", "Метионин (AUG — Старт, 1/64)", 0.05),
            ("UGG", "Триптофан (UGG, 1/64)", 0.04),
            ("UAA", "Стоп-кодон Охра (UAA)", -0.02),
            ("UAG", "Стоп-кодон Янтарь (UAG)", -0.02),
            ("UGA", "Стоп-кодон Опал (UGA)", -0.02),
        ]
        for aa_name, c_list in [
            ("Фенилаланин", ["UUU", "UUC"]), ("Тирозин", ["UAU", "UAC"]),
            ("Гистидин", ["CAU", "CAC"]), ("Глутамин", ["CAA", "CAG"]),
            ("Аспарагин", ["AAU", "AAC"]), ("Лизин", ["AAA", "AAG"]),
            ("Аспартат", ["GAU", "GAC"]), ("Глутамат", ["GAA", "GAG"]),
            ("Цистеин", ["UGU", "UGC"])
        ]:
            for c in c_list:
                codons_64.append((c, f"{aa_name} ({c}, 2/64)", 0.02))

        for c in ["AUU", "AUC", "AUA"]:
            codons_64.append((c, f"Изолейцин ({c}, 3/64)", 0.015))

        for aa_name, c_list in [
            ("Валин", ["GUU", "GUC", "GUA", "GUG"]),
            ("Пролин", ["CCU", "CCC", "CCA", "CCG"]),
            ("Треонин", ["ACU", "ACC", "ACA", "ACG"]),
            ("Аланин", ["GCU", "GCC", "GCA", "GCG"]),
            ("Глицин", ["GGU", "GGC", "GGA", "GGG"])
        ]:
            for c in c_list:
                codons_64.append((c, f"{aa_name} ({c}, 4/64)", 0.01))

        for aa_name, c_list in [
            ("Лейцин", ["UUA", "UUG", "CUU", "CUC", "CUA", "CUG"]),
            ("Серин", ["UCU", "UCC", "UCA", "UCG", "AGU", "AGC"]),
            ("Аргинин", ["CGU", "CGC", "CGA", "CGG", "AGA", "AGG"])
        ]:
            for c in c_list:
                codons_64.append((c, f"{aa_name} ({c}, 6/64)", 0.005))

        codon, label, pct = random.choice(codons_64)
        delta = int(self.shop_money * pct)
        self.shop_money = max(0, self.shop_money + delta)
        pct_str = f"{pct * 100:.1f}".rstrip("0").rstrip(".")

        if pct > 0:
            res_txt = (
                f"🎉 ВЫПАЛО: {label}!\n"
                f"Баланс увеличен на +{pct_str}% (+{delta} Б₽)! Теперь в кассе: {self.shop_money} Б₽.\n"
                "Следующее вращение будет доступно через 10 минут."
            )
            col = "#4ade80"
        else:
            res_txt = (
                f"💀 ВЫПАЛО: {label}!\n"
                f"Синтез прибыли остановлен: штраф {pct_str}% ({delta} Б₽)! Теперь в кассе: {self.shop_money} Б₽.\n"
                "Следующее вращение будет доступно через 10 минут."
            )
            col = "#ef4444"

        self.type_dialogue("none", "[ 🎡 КОЛЕСО ГЕНКОДА НА СТЕНЕ ]", col, res_txt, on_done=self.show_shop_actions)

    def upgrade_shop_tier(self, next_tier, cost):
        if self.shop_money < cost:
            showerror("Недостаточно БиоРублей", f"Для перехода на Уровень {next_tier} нужно {cost} Б₽!\nСейчас в кассе: {self.shop_money} Б₽.", parent=self.win)
            return
        self.shop_money -= cost
        self.shop_tier = next_tier
        self.enter_plinth_shop_tycoon()

    # --- ТАЙНАЯ ВЕТКА С КАНАДЦЕМ (ЗАХОРОНЕНИЕ ТОКСИЧНЫХ БИООТХОДОВ 50/50) ---
    def start_canadian_secret_branch(self):
        self.type_dialogue(
            "canadian",
            "[ КАНАДЕЦ В КЛЕТОЧКУ ]",
            "#f87171",
            "— Тсс... Закрой-ка дверь на засов, приятель! *оглядывается по сторонам*\n"
            "— У меня есть партия списанных мутагенных биоотходов и токсичного шлама из закрытых секторов. "
            "Если поможешь тайно замуровать контейнеры под твой дубовый плинтус — отсыплю сразу +10% от твоей кассы!\n"
            "— Но учти: если датчики утечки сработают — нам крышка. Рискнёшь?",
            on_done=self.show_canadian_risk_choices
        )

    def show_canadian_risk_choices(self):
        self.clear_choices()
        bonus = max(100, int(self.shop_money * 0.10))
        self.add_choice_btn(f"☠️ Согласиться на захоронение (Шанс 50/50: +{bonus} Б₽ или ТЮРЬМА)", self.resolve_canadian_gamble, bg="#7f1d1d")
        self.add_choice_btn("✋ Отказаться и вернуться за прилавок", self.enter_plinth_shop_tycoon, bg="#132236")

    def restart_from_prison(self):
        self.set_mood_theme("lab")
        self.canvas.delete("all")
        self.draw_main_hall_backdrop()
        self.show_role_choices()

    def test_interactive_led_floor(self):
        """Интерактивный стенд: наступаешь курсором на плитки — они загораются подсветкой"""
        self.shop_active = False
        self.enter_fullscreen_minigame()
        self.canvas.delete("all")
        self.lbl_location.config(text=f"МАГАЗИН «{self.shop_name.upper()}» — ТЕСТ СЕНСОРНОГО ПОЛА (УР. 10)")
        self.mg_status_lbl.config(text="[ ПРОВЕДИТЕ КУРСОРОМ («ШАГАЙТЕ») ПО ПЛИТКАМ ПОЛА, ЧТОБЫ ПРОВЕРИТЬ АВТО-ПОДСВЕТКУ ]", fg="#22d3ee")

        cols, rows = 12, 7
        margin_x, margin_y = 60, 40
        tile_w = (self.canvas_w - margin_x * 2) // cols
        tile_h = (self.canvas_h - margin_y * 2) // rows

        glow_colors = ["#22d3ee", "#38bdf8", "#a855f7", "#4ade80", "#f472b6", "#fde047"]
        tiles = {}

        for r in range(rows):
            for c in range(cols):
                x0 = margin_x + c * tile_w
                y0 = margin_y + r * tile_h
                tid = self.canvas.create_rectangle(x0, y0, x0 + tile_w - 3, y0 + tile_h - 3, fill="#0b1324", outline="#1e293b", width=2)
                tiles[(r, c)] = {"id": tid, "timer": 0, "color": "#22d3ee"}

        running = {"active": True}

        def on_step(event):
            c = (event.x - margin_x) // tile_w
            r = (event.y - margin_y) // tile_h
            if (r, c) in tiles:
                t = tiles[(r, c)]
                if t["timer"] == 0:
                    t["color"] = random.choice(glow_colors)
                t["timer"] = 18
                self.canvas.itemconfig(t["id"], fill=t["color"], outline="white")

        def fade_loop():
            if not running["active"] or not self.win.winfo_exists():
                return
            for t in tiles.values():
                if t["timer"] > 0:
                    t["timer"] -= 1
                    if t["timer"] == 0:
                        self.canvas.itemconfig(t["id"], fill="#0b1324", outline="#1e293b")
            self.win.after(45, fade_loop)

        def finish_floor_test():
            running["active"] = False
            self.canvas.unbind("<Motion>")
            for w in self.canvas.winfo_children():
                w.destroy()
            self.exit_fullscreen_minigame()
            self.shop_active = True
            self.start_shop_passive_income()
            self.enter_plinth_shop_tycoon()

        self.canvas.bind("<Motion>", on_step)
        done_btn = Button(
            self.canvas, text="✅ ЗАВЕРШИТЬ ТЕСТ ПОДСВЕТКИ", font=("Courier New", 11, "bold"),
            bg="#0e7490", fg="white", bd=3, relief=RAISED, cursor="hand2", padx=16, pady=6, command=finish_floor_test
        )
        done_btn.place(relx=0.5, rely=0.93, anchor=CENTER)
        fade_loop()

    def plinth_tycoon_finale(self):
        """Секретная концовка Магната напольных покрытий"""
        self.shop_active = False
        self.type_dialogue(
            "yupk",
            "[ШИФРОВКА] Ю.П.К.",
            "#4ade80",
            f"— Кто бы мог подумать, {self.player_name}... Пришёл к нам обычным продавцом плинтуса, "
            f"а построил империю «{self.shop_name}» с капиталом {self.shop_money} Б₽ и оснастил весь комплекс «БИОФАГ» умными полами с авто-подсветкой!\n"
            "— Теперь даже при сбое генератора вся лаборатория светится под ногами как взлётная полоса. Секретная концовка «МАГНАТ ПЛИНТУСА» открыта!",
            on_done=lambda: self.add_choice_btn("🔄 Вернуться в главный зал «БИОФАГ» (Выбор других профессий)", self.restart_from_prison, bg="#143d26")
        )

if __name__ == "__main__":
    root = Tk()
    splash = Toplevel(root)
    splash.title("Загрузка...")
    splash.overrideredirect(True)
     
    base_dir = os.path.dirname(os.path.abspath(sys.argv[0]))
    logo_path = os.path.join(base_dir, "logo.png")
    try:
        icon_img = ImageTk.PhotoImage(PILImage.open(logo_path))
        root.iconphoto(True, icon_img)
    except Exception:
        pass
    
    try:
        img = PILImage.open(logo_path)
        img = img.resize((400, 400), PILImage.Resampling.LANCZOS)
        photo = ImageTk.PhotoImage(img)
        lbl = Label(splash, image=photo, bg="#22b14c")
        lbl.image = photo
        lbl.pack()
    except Exception:
        lbl = Label(splash, text="BioGenio Loading...", font=("Arial", 24), bg="#2d4a43", fg="white", padx=20, pady=20)
        lbl.pack()

    splash.update_idletasks()
    x = (splash.winfo_screenwidth() // 2) - (splash.winfo_width() // 2)
    y = (splash.winfo_screenheight() // 2) - (splash.winfo_height() // 2)
    splash.geometry(f"+{x}+{y}")
    
    root.withdraw()
    root.after(1500, lambda: [splash.destroy(), root.deiconify()])
    app = BioApp(root)
    root.mainloop()
