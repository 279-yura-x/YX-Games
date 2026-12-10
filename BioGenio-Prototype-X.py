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
        self.hard_q_text = None
        self.hard_user_ans = None
        self.hard_ref_ans = None
        
        self.file_preview = None
        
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
        notepad_main = ttk.Frame(self.notebook)
        self.notebook.add(notepad_main, text="Блокнот")
        
        note_sub_nb = ttk.Notebook(notepad_main)
        note_sub_nb.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # --- Подвкладка 1: Рабочая зона (Текст + Холст + Доска) ---
        notepad_frame = ttk.Frame(note_sub_nb)
        note_sub_nb.add(notepad_frame, text="📝 Блокнот")
        
        # --- Подвкладка 2: Файлы (PPTX, ODP, PDF) ---
        files_frame = ttk.Frame(note_sub_nb)
        note_sub_nb.add(files_frame, text="📁 Файлы")
        self.setup_files_tab(files_frame)
        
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
        
    def load_saved_files(self):
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        self.files_db_path = os.path.join(base_dir, "bio_files.json")
        try:
            if os.path.exists(self.files_db_path) and os.path.getsize(self.files_db_path) > 0:
                with open(self.files_db_path, "r", encoding="utf-8") as f:
                    self.library_files = json.load(f)
                return
        except Exception:
            pass
        self.library_files = {}

    def save_library_files(self):
        try:
            with open(self.files_db_path, "w", encoding="utf-8") as f:
                json.dump(self.library_files, f, ensure_ascii=False, indent=4)
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить список файлов: {e}")

    def refresh_files_tree(self):
        for item in self.files_tree.get_children():
            self.files_tree.delete(item)
            
        groups = {"PPTX": "📊 Презентации PPTX", "ODP": "🔮 Презентации ODP", "PDF": "📕 Документы PDF", "OTHER": "📄 Другие файлы"}
        nodes = {}
        
        for f_id, info in sorted(self.library_files.items(), key=lambda x: x[1]["name"].lower()):
            ext = info.get("ext", "").upper()
            grp_key = ext if ext in ("PPTX", "ODP", "PDF") else "OTHER"
            if grp_key not in nodes:
                nodes[grp_key] = self.files_tree.insert("", END, text=groups[grp_key], open=True)
            self.files_tree.insert(nodes[grp_key], END, iid=f_id, text=info["name"])

    def add_library_file(self):
        paths = askopenfilename(
            multiple=True,
            filetypes=[
                ("Учебные материалы", "*.pdf *.pptx *.odp"),
                ("Презентации PowerPoint", "*.pptx"),
                ("Презентации OpenDocument", "*.odp"),
                ("PDF документы", "*.pdf"),
                ("Все файлы", "*.*")
            ]
        )
        if not paths:
            return
        for path in paths:
            name = os.path.basename(path)
            ext = os.path.splitext(name)[1].lstrip(".").upper()
            f_id = f"file_{random.randint(100000, 999999)}"
            self.library_files[f_id] = {"name": name, "path": path, "ext": ext}
        self.save_library_files()
        self.refresh_files_tree()

    def extract_presentation_text(self, path, ext):
        """Встроенный парсер текста из .pptx и .odp без сторонних библиотек"""
        slides_out = []
        try:
            with self.zipfile_mod.ZipFile(path, 'r') as z:
                if ext == "PPTX":
                    slide_files = sorted(
                        [f for f in z.namelist() if f.startswith("ppt/slides/slide") and f.endswith(".xml")],
                        key=lambda s: int(''.join(filter(str.isdigit, s)) or 0)
                    )
                    for idx, sf in enumerate(slide_files, 1):
                        root_xml = self.et_mod.fromstring(z.read(sf))
                        texts = [el.text for el in root_xml.iter() if el.tag.endswith('}t') and el.text]
                        slides_out.append(f"--- Слайд {idx} ---\n" + " ".join(texts))
                elif ext == "ODP":
                    if "content.xml" in z.namelist():
                        root_xml = self.et_mod.fromstring(z.read("content.xml"))
                        pages = [el for el in root_xml.iter() if el.tag.endswith('}page')]
                        for idx, page in enumerate(pages, 1):
                            texts = [t.strip() for t in page.itertext() if t.strip()]
                            slides_out.append(f"--- Слайд {idx} ---\n" + " ".join(texts))
        except Exception as e:
            return f"[Не удалось извлечь текст со слайдов: {e}]"
        return "\n\n".join(slides_out) if slides_out else "[Слайды не содержат текста или защищены]"

    def launch_selected_file(self):
        sel = self.files_tree.selection()
        if not sel or sel[0] not in self.library_files:
            showerror("Внимание", "Выберите файл из списка слева!")
            return
        path = self.library_files[sel[0]]["path"]
        if not os.path.exists(path):
            showerror("Ошибка", f"Файл не найден:\n{path}")
            return
        try:
            if sys.platform.startswith("win"):
                os.startfile(path)
            else:
                webbrowser.open(f"file://{os.path.abspath(path)}")
        except Exception as e:
            showerror("Ошибка запуска", f"Не удалось открыть файл:\n{e}")

    def remove_library_file(self):
        sel = self.files_tree.selection()
        if not sel or sel[0] not in self.library_files:
            return
        if askyesno("Удаление", f"Убрать «{self.library_files[sel[0]]['name']}» из библиотеки BioGenio?"):
            del self.library_files[sel[0]]
            self.slide_canvas.delete("all")
            self.save_library_files()
            self.refresh_files_tree()

    def setup_files_tab(self, parent):
        """Встроенный визуальный просмотрщик презентаций (.pptx, .odp) и PDF"""
        import zipfile
        import xml.etree.ElementTree as ET
        import subprocess
        import tempfile
        self.zipfile_mod = zipfile
        self.et_mod = ET
        self.subprocess_mod = subprocess
        self.tempfile_mod = tempfile
        
        self.load_saved_files()
        self.current_doc_pages = []  # Список PIL-изображений слайдов/страниц
        self.current_page_idx = 0
        self.slide_zoom = 1.0
        
        top_bar = ttk.Frame(parent)
        top_bar.pack(fill=X, padx=10, pady=6)
        
        ttk.Button(top_bar, text="➕ Загрузить (PDF / PPTX / ODP)", command=self.add_library_file, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(top_bar, text="🚀 Внешний запуск", command=self.launch_selected_file, style="Gray.TButton").pack(side=LEFT, padx=3)
        ttk.Button(top_bar, text="📌 Слайд на Доску", command=self.send_slide_to_board, style="Orange.TButton").pack(side=LEFT, padx=3)
        ttk.Button(top_bar, text="❌ Удалить", command=self.remove_library_file, style="Gray.TButton").pack(side=RIGHT, padx=3)
        
        paned = ttk.PanedWindow(parent, orient=HORIZONTAL)
        paned.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        # Левая колонка: список файлов
        left_frame = ttk.LabelFrame(paned, text="Библиотека материалов")
        paned.add(left_frame, weight=1)
        
        f_scroll = ttk.Scrollbar(left_frame)
        f_scroll.pack(side=RIGHT, fill=Y)
        
        self.files_tree = ttk.Treeview(left_frame, show="tree", yscrollcommand=f_scroll.set, selectmode="browse")
        self.files_tree.pack(fill=BOTH, expand=True, padx=3, pady=3)
        f_scroll.config(command=self.files_tree.yview)
        self.files_tree.bind("<<TreeviewSelect>>", self.on_library_file_selected)
        
        # Правая колонка: Визуальный слайд-ридер
        right_frame = ttk.LabelFrame(paned, text="Просмотр слайдов и страниц")
        paned.add(right_frame, weight=3)
        
        # Панель навигации по слайдам
        nav_bar = ttk.Frame(right_frame)
        nav_bar.pack(fill=X, padx=6, pady=4)
        
        ttk.Button(nav_bar, text="◀ Пред.", command=self.prev_slide, style="Mint.TButton").pack(side=LEFT, padx=2)
        self.slide_counter_lbl = ttk.Label(nav_bar, text="Слайд: 0 / 0", font=("Arial", 10, "bold"))
        self.slide_counter_lbl.pack(side=LEFT, padx=10)
        ttk.Button(nav_bar, text="След. ▶", command=self.next_slide, style="Mint.TButton").pack(side=LEFT, padx=2)
        
        ttk.Button(nav_bar, text="🔍 +", command=lambda: self.change_slide_zoom(0.15), style="Gray.TButton").pack(side=RIGHT, padx=2)
        ttk.Button(nav_bar, text="🔍 -", command=lambda: self.change_slide_zoom(-0.15), style="Gray.TButton").pack(side=RIGHT, padx=2)
        ttk.Button(nav_bar, text="📄 Текст слайдов", command=self.show_extracted_text_popup, style="Gray.TButton").pack(side=RIGHT, padx=8)
        
        # Холст для отображения слайда со скроллбарами
        canvas_box = ttk.Frame(right_frame)
        canvas_box.pack(fill=BOTH, expand=True, padx=4, pady=4)
        
        v_scroll = ttk.Scrollbar(canvas_box, orient=VERTICAL)
        v_scroll.pack(side=RIGHT, fill=Y)
        h_scroll = ttk.Scrollbar(canvas_box, orient=HORIZONTAL)
        h_scroll.pack(side=BOTTOM, fill=X)
        
        self.slide_canvas = Canvas(canvas_box, bg="#1e1e1e", yscrollcommand=v_scroll.set, xscrollcommand=h_scroll.set)
        self.slide_canvas.pack(fill=BOTH, expand=True)
        v_scroll.config(command=self.slide_canvas.yview)
        h_scroll.config(command=self.slide_canvas.xview)
        
        # Перелистывание слайдов стрелками клавиатуры
        self.slide_canvas.bind("<Left>", lambda e: self.prev_slide())
        self.slide_canvas.bind("<Right>", lambda e: self.next_slide())
        self.slide_canvas.bind("<Button-1>", lambda e: self.slide_canvas.focus_set())
        
        self.refresh_files_tree()

    def on_library_file_selected(self, event):
        sel = self.files_tree.selection()
        if not sel or sel[0] not in self.library_files:
            return
        info = self.library_files[sel[0]]
        path, ext = info["path"], info["ext"]
        self.current_selected_file = info
        
        if not os.path.exists(path):
            showerror("Ошибка", "Файл не найден по сохранённому пути!")
            return
            
        self.slide_canvas.delete("all")
        self.slide_canvas.create_text(300, 180, text="⏳ Сборка слайдов и изображений...", fill="white", font=("Arial", 13, "bold"))
        self.root.update()
        
        try:
            if ext == "PDF":
                try:
                    import pymupdf as fitz
                except ImportError:
                    self.slide_canvas.delete("all")
                    self.slide_canvas.create_text(
                        320, 180,
                        text="Для просмотра PDF установите:\npip install pymupdf",
                        fill="#ff6666", font=("Courier New", 12, "bold"), justify=CENTER
                    )
                    return
                doc = fitz.open(path)
                self.current_doc_pages.clear()
                for page in doc:
                    pix = page.get_pixmap(matrix=fitz.Matrix(1.5, 1.5))
                    pil_page = PILImage.frombytes("RGB", [pix.width, pix.height], pix.samples)
                    self.current_doc_pages.append(pil_page)
                doc.close()
                
            elif ext == "PPTX":
                self.current_doc_pages = self.render_pptx_standalone(path)
            elif ext == "ODP":
                self.current_doc_pages = self.render_odp_standalone(path)
            else:
                self.slide_canvas.delete("all")
                self.slide_canvas.create_text(320, 180, text="Нажмите «🚀 Внешний запуск» для этого формата.", fill="white", font=("Arial", 12))
                return

            self.current_page_idx = 0
            self.slide_zoom = 1.0
            self.render_current_slide()
            
        except Exception as e:
            showerror("Ошибка рендера", f"Не удалось отобразить документ: {e}")

    def render_pptx_standalone(self, path):
        """Полностью автономный рендер .pptx (картинки + текст + координаты) без PowerPoint"""
        import io
        from PIL import ImageFont
        pages = []
        W, H = 960, 540
        
        with self.zipfile_mod.ZipFile(path, 'r') as z:
            # Читаем реальный размер слайда из presentation.xml (в EMU)
            slide_w_emu, slide_h_emu = 12192000, 6858000
            if "ppt/presentation.xml" in z.namelist():
                p_xml = self.et_mod.fromstring(z.read("ppt/presentation.xml"))
                for el in p_xml.iter():
                    if el.tag.endswith("}sldSz"):
                        slide_w_emu = int(el.attrib.get("cx", slide_w_emu))
                        slide_h_emu = int(el.attrib.get("cy", slide_h_emu))
                        
            slide_files = sorted(
                [f for f in z.namelist() if f.startswith("ppt/slides/slide") and f.endswith(".xml")],
                key=lambda s: int(''.join(filter(str.isdigit, s)) or 0)
            )
            
            try:
                font_reg = ImageFont.truetype("arial.ttf", 18)
                font_title = ImageFont.truetype("arialbd.ttf", 24)
            except Exception:
                font_reg = ImageFont.load_default()
                font_title = font_reg

            for sf in slide_files:
                canvas_img = PILImage.new("RGB", (W, H), "white")
                draw = ImageDraw.Draw(canvas_img)
                
                # Карта связей слайда (rId -> путь к картинке внутри архива)
                rels = {}
                rels_path = f"ppt/slides/_rels/{os.path.basename(sf)}.rels"
                if rels_path in z.namelist():
                    r_xml = self.et_mod.fromstring(z.read(rels_path))
                    for rel in r_xml.iter():
                        if rel.tag.endswith("}Relationship"):
                            r_id = rel.attrib.get("Id")
                            target = rel.attrib.get("Target", "").replace("../", "ppt/")
                            rels[r_id] = target

                s_xml = self.et_mod.fromstring(z.read(sf))
                
                # Ищем все элементы на слайде (фигуры с текстом sp и картинки pic)
                for elem in s_xml.iter():
                    tag_clean = elem.tag.split("}")[-1]
                    
                    # 1. Отрисовка изображений (pic)
                    if tag_clean == "pic":
                        r_embed = None
                        x, y, w, h = 0, 0, 200, 200
                        for sub in elem.iter():
                            st = sub.tag.split("}")[-1]
                            if st == "blip":
                                for k, v in sub.attrib.items():
                                    if k.endswith("}embed"):
                                        r_embed = v
                            elif st == "off":
                                x = int(int(sub.attrib.get("x", 0)) / slide_w_emu * W)
                                y = int(int(sub.attrib.get("y", 0)) / slide_h_emu * H)
                            elif st == "ext":
                                w = max(10, int(int(sub.attrib.get("cx", 0)) / slide_w_emu * W))
                                h = max(10, int(int(sub.attrib.get("cy", 0)) / slide_h_emu * H))
                        if r_embed and r_embed in rels and rels[r_embed] in z.namelist():
                            try:
                                pic_bytes = z.read(rels[r_embed])
                                p_img = PILImage.open(io.BytesIO(pic_bytes)).convert("RGBA")
                                p_img = p_img.resize((w, h), PILImage.Resampling.LANCZOS)
                                canvas_img.paste(p_img, (x, y), p_img)
                            except Exception:
                                pass

                    # 2. Отрисовка текстовых блоков (sp)
                    elif tag_clean == "sp":
                        x, y, w, h = 40, 40, W - 80, 100
                        paragraphs = []
                        for sub in elem.iter():
                            st = sub.tag.split("}")[-1]
                            if st == "off":
                                x = int(int(sub.attrib.get("x", 0)) / slide_w_emu * W)
                                y = int(int(sub.attrib.get("y", 0)) / slide_h_emu * H)
                            elif st == "ext":
                                w = max(50, int(int(sub.attrib.get("cx", 0)) / slide_w_emu * W))
                                h = max(20, int(int(sub.attrib.get("cy", 0)) / slide_h_emu * H))
                            elif st == "p":
                                p_txt = "".join(t.text for t in sub.iter() if t.tag.endswith("}t") and t.text)
                                if p_txt.strip():
                                    paragraphs.append(p_txt.strip())
                        if paragraphs:
                            curr_y = y
                            use_font = font_title if y < 130 else font_reg
                            chars_per_line = max(15, int(w / 10))
                            for para in paragraphs:
                                # Перенос длинных строк по ширине блока
                                words = para.split()
                                line = ""
                                for word in words:
                                    if len(line) + len(word) + 1 <= chars_per_line:
                                        line = (line + " " + word).strip()
                                    else:
                                        draw.text((x, curr_y), line, fill="#111111", font=use_font)
                                        curr_y += 24
                                        line = word
                                if line:
                                    draw.text((x, curr_y), line, fill="#111111", font=use_font)
                                    curr_y += 26
                                    
                draw.rectangle([0, 0, W - 1, H - 1], outline="#cccccc", width=2)
                pages.append(canvas_img)
        return pages

    def render_odp_standalone(self, path):
        """Автономный рендер .odp (картинки + текст)"""
        import io
        from PIL import ImageFont
        pages = []
        W, H = 960, 540
        try:
            font_reg = ImageFont.truetype("arial.ttf", 18)
        except Exception:
            font_reg = ImageFont.load_default()
            
        with self.zipfile_mod.ZipFile(path, 'r') as z:
            if "content.xml" not in z.namelist():
                return pages
            root_xml = self.et_mod.fromstring(z.read("content.xml"))
            for page in [el for el in root_xml.iter() if el.tag.endswith("}page")]:
                canvas_img = PILImage.new("RGB", (W, H), "white")
                draw = ImageDraw.Draw(canvas_img)
                curr_y = 35
                
                for frame in [el for el in page.iter() if el.tag.endswith("}frame")]:
                    img_el = next((el for el in frame.iter() if el.tag.endswith("}image")), None)
                    if img_el is not None:
                        href = next((v for k, v in img_el.attrib.items() if k.endswith("}href")), "")
                        if href in z.namelist():
                            try:
                                p_img = PILImage.open(io.BytesIO(z.read(href))).convert("RGBA")
                                p_img.thumbnail((420, 320), PILImage.Resampling.LANCZOS)
                                canvas_img.paste(p_img, (W - p_img.width - 40, 80), p_img)
                            except Exception:
                                pass
                    else:
                        for p_el in [el for el in frame.iter() if el.tag.endswith("}p")]:
                            txt = "".join(p_el.itertext()).strip()
                            if txt:
                                draw.text((40, curr_y), txt[:65], fill="#111111", font=font_reg)
                                curr_y += 28
                                
                draw.rectangle([0, 0, W - 1, H - 1], outline="#cccccc", width=2)
                pages.append(canvas_img)
        return pages

    def render_current_slide(self):
        self.slide_canvas.delete("all")
        total = len(self.current_doc_pages)
        if total == 0:
            self.slide_counter_lbl.config(text="Слайд: 0 / 0")
            return
            
        self.slide_counter_lbl.config(text=f"Слайд: {self.current_page_idx + 1} / {total}")
        orig_img = self.current_doc_pages[self.current_page_idx]
        
        new_w = max(50, int(orig_img.width * self.slide_zoom))
        new_h = max(50, int(orig_img.height * self.slide_zoom))
        resized = orig_img.resize((new_w, new_h), PILImage.Resampling.LANCZOS)
        
        self.current_slide_tk = ImageTk.PhotoImage(resized)
        self.slide_canvas.create_image(20, 20, anchor=NW, image=self.current_slide_tk)
        self.slide_canvas.config(scrollregion=(0, 0, new_w + 40, new_h + 40))

    def prev_slide(self):
        if self.current_doc_pages and self.current_page_idx > 0:
            self.current_page_idx -= 1
            self.render_current_slide()

    def next_slide(self):
        if self.current_doc_pages and self.current_page_idx < len(self.current_doc_pages) - 1:
            self.current_page_idx += 1
            self.render_current_slide()

    def change_slide_zoom(self, delta):
        if not self.current_doc_pages:
            return
        self.slide_zoom = max(0.3, min(2.5, self.slide_zoom + delta))
        self.render_current_slide()

    def send_slide_to_board(self):
        """Сохраняет текущий слайд как картинку и сразу кидает его на Интерактивную доску"""
        if not self.current_doc_pages:
            showerror("Внимание", "Сначала откройте слайд или страницу PDF!")
            return
        temp_img_path = os.path.join(self.tempfile_mod.gettempdir(), f"slide_{random.randint(10000,99999)}.png")
        self.current_doc_pages[self.current_page_idx].save(temp_img_path)
        self.create_board_element(180, 180, "image", temp_img_path)
        showinfo("Готово", f"Слайд №{self.current_page_idx + 1} добавлен на Интерактивную доску!")

    def show_extracted_text_popup(self):
        if not hasattr(self, "current_selected_file"):
            return
        info = self.current_selected_file
        if info["ext"] not in ("PPTX", "ODP"):
            showinfo("Инфо", "Извлечение текста доступно для презентаций PPTX и ODP.")
            return
        txt_win = Toplevel(self.root)
        txt_win.title(f"Текст презентации: {info['name']}")
        txt_win.geometry("550x450")
        box = Text(txt_win, wrap=WORD, font=("Courier New", 11))
        box.pack(fill=BOTH, expand=True, padx=10, pady=10)
        box.insert(END, self.extract_presentation_text(info["path"], info["ext"]))

    def refresh_files_tree(self):
        for item in self.files_tree.get_children():
            self.files_tree.delete(item)
            
        groups = {"PPTX": "📊 Презентации PPTX", "ODP": "🔮 Презентации ODP", "PDF": "📕 Документы PDF", "OTHER": "📄 Другие файлы"}
        nodes = {}
        
        for f_id, info in sorted(self.library_files.items(), key=lambda x: x[1]["name"].lower()):
            ext = info.get("ext", "").upper()
            grp_key = ext if ext in ("PPTX", "ODP", "PDF") else "OTHER"
            if grp_key not in nodes:
                nodes[grp_key] = self.files_tree.insert("", END, text=groups[grp_key], open=True)
            self.files_tree.insert(nodes[grp_key], END, iid=f_id, text=info["name"])

    def add_library_file(self):
        paths = askopenfilename(
            multiple=True,
            filetypes=[
                ("Учебные материалы", "*.pdf *.pptx *.odp"),
                ("Презентации PowerPoint", "*.pptx"),
                ("Презентации OpenDocument", "*.odp"),
                ("PDF документы", "*.pdf"),
                ("Все файлы", "*.*")
            ]
        )
        if not paths:
            return
        for path in paths:
            name = os.path.basename(path)
            ext = os.path.splitext(name)[1].lstrip(".").upper()
            f_id = f"file_{random.randint(100000, 999999)}"
            self.library_files[f_id] = {"name": name, "path": path, "ext": ext}
        self.save_library_files()
        self.refresh_files_tree()

    def extract_presentation_text(self, path, ext):
        """Встроенный парсер текста из .pptx и .odp без сторонних библиотек"""
        slides_out = []
        try:
            with self.zipfile_mod.ZipFile(path, 'r') as z:
                if ext == "PPTX":
                    slide_files = sorted(
                        [f for f in z.namelist() if f.startswith("ppt/slides/slide") and f.endswith(".xml")],
                        key=lambda s: int(''.join(filter(str.isdigit, s)) or 0)
                    )
                    for idx, sf in enumerate(slide_files, 1):
                        root_xml = self.et_mod.fromstring(z.read(sf))
                        texts = [el.text for el in root_xml.iter() if el.tag.endswith('}t') and el.text]
                        slides_out.append(f"--- Слайд {idx} ---\n" + " ".join(texts))
                elif ext == "ODP":
                    if "content.xml" in z.namelist():
                        root_xml = self.et_mod.fromstring(z.read("content.xml"))
                        pages = [el for el in root_xml.iter() if el.tag.endswith('}page')]
                        for idx, page in enumerate(pages, 1):
                            texts = [t.strip() for t in page.itertext() if t.strip()]
                            slides_out.append(f"--- Слайд {idx} ---\n" + " ".join(texts))
        except Exception as e:
            return f"[Не удалось извлечь текст со слайдов: {e}]"
        return "\n\n".join(slides_out) if slides_out else "[Слайды не содержат текста или защищены]"

    def launch_selected_file(self):
        sel = self.files_tree.selection()
        if not sel or sel[0] not in self.library_files:
            showerror("Внимание", "Выберите файл из списка слева!")
            return
        path = self.library_files[sel[0]]["path"]
        if not os.path.exists(path):
            showerror("Ошибка", f"Файл не найден:\n{path}")
            return
        try:
            if sys.platform.startswith("win"):
                os.startfile(path)
            else:
                webbrowser.open(f"file://{os.path.abspath(path)}")
        except Exception as e:
            showerror("Ошибка запуска", f"Не удалось открыть файл:\n{e}")

    def copy_preview_to_notepad(self):
        if not hasattr(self, "current_selected_file"):
            showerror("Внимание", "Сначала выберите презентацию в списке!")
            return
        info = self.current_selected_file
        if info["ext"] not in ("PPTX", "ODP"):
            showerror("Ошибка", "Перенос текста поддерживается только для презентаций PPTX и ODP.")
            return
        content = self.extract_presentation_text(info["path"], info["ext"])
        if content:
            self.text_area.insert(END, f"\n\n=== {info['name']} ===\n{content}\n")
            showinfo("BioGenio", "Текст презентации перенесён в Блокнот!")

    def clear_board(self):
        """Полная очистка интерактивной доски"""
        if askyesno("Очистка доски", "Вы уверены, что хотите полностью очистить интерактивную доску?"):
            self.board_canvas.delete("all")
            self.board_elements.clear()
            self.board_connections.clear()
            self.board_objects.clear()
            self.linking_source = None
            self.board_zoom = 1.0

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
                orig_copy = img.copy()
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
                    "type": "image", "data": data, "rect_id": rect_id, "child_id": img_id,
                    "x": x, "y": y, "orig_pil": orig_copy, "tk_img": tk_img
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
            finish_reply(
                "[ОШИБКА ПРОТОКОЛА МАСКИРОВКИ]\n"
                "«Юридический Персональный Компьютер»? Какая глупая легенда для отчётов...\n"
                "Ю.П.К. — это закрытая лаборатория, где вывели Царство Проекты. "
                "Настоящее имя основателя стёрто из памяти."
            )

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
            "[ПАМЯТЬ Я.Д.Р.О.]: Проверка целостности сектора 7-Г завершена. Ошибок не обнаружено... почти.",
            "[ЗАМЕТКА БЁ]: Уровень концентрации БЁ-гения стабильно высокий. Продолжаем исследования!",
            "[ПАМЯТЬ Я.Д.Р.О.]: Генетика не ждёт!",
            "[Protocol-PROTHERIA]: Микромир ждёт, быстрее переходи!"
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
        """Синхронное масштабирование всех карточек, текста и картинок на доске"""
        delta = direct if direct else (1 if event.delta > 0 else -1)
        factor = 1.1 if delta > 0 else 0.9
        
        new_zoom = self.board_zoom * factor
        if not (0.25 <= new_zoom <= 3.0):
            return
            
        self.board_zoom = new_zoom
        mx, my = event.x, event.y
        
        # 1. Масштабируем только координаты центров карточек и линии связей
        for tag, elem in self.board_elements.items():
            elem["x"] = mx + (elem["x"] - mx) * factor
            elem["y"] = my + (elem["y"] - my) * factor
            cx, cy = elem["x"], elem["y"]
            
            if elem["type"] == "text":
                # Масштабируем шрифт пропорционально зуму (без жесткого обрезания, ломающего рамку)
                font_sz = max(4, round(11 * self.board_zoom))
                wrap_w = max(30, round(120 * self.board_zoom))
                pad_x = max(2, round(8 * self.board_zoom))
                pad_y = max(2, round(5 * self.board_zoom))
                
                self.board_canvas.itemconfig(
                    elem["child_id"],
                    font=("Arial", font_sz, "italic"),
                    width=wrap_w
                )
                self.board_canvas.coords(elem["child_id"], cx, cy)
                bbox = self.board_canvas.bbox(elem["child_id"])
                if bbox:
                    self.board_canvas.coords(
                        elem["rect_id"],
                        bbox[0] - pad_x, bbox[1] - pad_y,
                        bbox[2] + pad_x, bbox[3] + pad_y
                    )
                    
            elif elem["type"] == "image":
                if "orig_pil" not in elem and os.path.exists(elem["data"]):
                    elem["orig_pil"] = PILImage.open(elem["data"])
                if "orig_pil" in elem:
                    img = elem["orig_pil"].copy()
                    target_size = max(16, int(90 * self.board_zoom))
                    img.thumbnail((target_size, target_size), PILImage.Resampling.LANCZOS)
                    tk_img = ImageTk.PhotoImage(img)
                    elem["tk_img"] = tk_img
                    self.board_canvas.itemconfig(elem["child_id"], image=tk_img)
                    
                    pad = max(1, round(3 * self.board_zoom))
                    half_w = (img.width / 2) + pad
                    half_h = (img.height / 2) + pad
                    self.board_canvas.coords(elem["child_id"], cx, cy)
                    self.board_canvas.coords(
                        elem["rect_id"],
                        cx - half_w, cy - half_h, cx + half_w, cy + half_h
                    )

        # 2. Перерисовываем стрелки строго по новым центрам карточек
        for id_from, id_to, line_id in self.board_connections:
            if id_from in self.board_elements and id_to in self.board_elements:
                x1, y1 = self.board_elements[id_from]["x"], self.board_elements[id_from]["y"]
                x2, y2 = self.board_elements[id_to]["x"], self.board_elements[id_to]["y"]
                self.board_canvas.coords(line_id, x1, y1, x2, y2)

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
        
        self.seq_result.insert(END, f" Найдено кодирующих участков (пептидов): {len(peptides)}\n\n")
        for idx, (aa_list, st_codon) in enumerate(peptides, 1):
            status = f"стоп-кодон {st_codon}" if st_codon else "обрыв цепи (нет стоп-кодона)"
            self.seq_result.insert(END, f" Пептид №{idx} ({len(aa_list)} аминокислот, {status}):\n  ")
            self.seq_result.insert(END, " — ".join(aa_list) if aa_list else "[Пустой пептид]", "coding")
            self.seq_result.insert(END, "\n\n")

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
        
        # ================= ПОДВКЛАДКА 2: СИСТЕМАТИКА (КЛАДИСТИКА) =================
        tax_tab = ttk.Frame(ref_notebook)
        ref_notebook.add(tax_tab, text="🌿 Систематика")
        self.load_taxonomy()
        
        tax_top = ttk.Frame(tax_tab)
        tax_top.pack(fill=X, padx=5, pady=5)
        
        ttk.Button(tax_top, text="➕ Клада", command=lambda: self.add_node_popup("clade"), style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="🧬 Вид", command=lambda: self.add_node_popup("species"), style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="✏️ Описание", command=self.edit_taxon_note_popup, style="Mint.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="📌 На доску", command=self.send_taxon_to_board, style="Orange.TButton").pack(side=LEFT, padx=3)
        ttk.Button(tax_top, text="❌ Удалить", command=self.delete_selected_taxon, style="Gray.TButton").pack(side=RIGHT, padx=3)
        
        tax_paned = ttk.PanedWindow(tax_tab, orient=HORIZONTAL)
        tax_paned.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        tax_left = ttk.LabelFrame(tax_paned, text="Филогенетическое древо (кликните по узлу)")
        tax_paned.add(tax_left, weight=1)
        
        tax_scroll = ttk.Scrollbar(tax_left)
        tax_scroll.pack(side=RIGHT, fill=Y)
        
        self.tax_tree = ttk.Treeview(tax_left, show="tree", yscrollcommand=tax_scroll.set, selectmode="browse")
        self.tax_tree.pack(fill=BOTH, expand=True, padx=2, pady=2)
        tax_scroll.config(command=self.tax_tree.yview)
        self.tax_tree.bind("<<TreeviewSelect>>", self.on_taxon_selected)
        
        tax_right = ttk.LabelFrame(tax_paned, text="Паспорт таксона / Синапоморфии")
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
        # ================= ПОДВКЛАДКА 4: ТРЕНАЖЁР =================
        trainer_tab = ttk.Frame(ref_notebook)
        ref_notebook.add(trainer_tab, text="🎓 Тренажёр")
        self.setup_trainer_tab(trainer_tab)

        self.root.after(100, self.refresh_term_list)
        self.root.after(120, self.refresh_taxonomy_tree)
        
    def load_taxonomy(self):
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        self.tax_filename = os.path.join(base_dir, "bio_cladistics.json")
        default_tree = {
            "euk": {"parent": None, "type": "clade", "name": "Eukaryota (Эукариоты)", "latin": "", "notes": "Наличие ядра и мембранных органоидов."},
            "amor": {"parent": "euk", "type": "clade", "name": "Amorphea (Аморфеи)", "latin": "", "notes": "Одножгутиковые предки; слияние генов дигидрофолатредуктазы и тимидилатсинтазы."},
            "opis": {"parent": "amor", "type": "clade", "name": "Opisthokonta (Заднежгутиковые)", "latin": "", "notes": "Один задний гладкий жгутик, плоские кристы митохондрий."},
            "diaph": {"parent": "euk", "type": "clade", "name": "Diaphoretickes (Диафоретики)", "latin": "", "notes": "Супергруппа, объединяющая архепластид и TSAR."},
            "tsar": {"parent": "diaph", "type": "clade", "name": "TSAR", "latin": "", "notes": "Телонемиды, страменопилы, альвеоляты и ризарии."},
            "arch": {"parent": "diaph", "type": "clade", "name": "Archaeplastida (Архепластиды)", "latin": "", "notes": "Первичный эндосимбиоз с цианобактерией (двумембранные пластиды)."}
        }
        try:
            if os.path.exists(self.tax_filename) and os.path.getsize(self.tax_filename) > 0:
                with open(self.tax_filename, "r", encoding="utf-8") as f:
                    self.clado_nodes = json.load(f)
                return
        except Exception:
            pass
        self.clado_nodes = default_tree
        self.save_taxonomy()

    def save_taxonomy(self):
        try:
            with open(self.tax_filename, "w", encoding="utf-8") as f:
                json.dump(self.clado_nodes, f, ensure_ascii=False, indent=4)
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить древо: {e}")

    def refresh_taxonomy_tree(self):
        for item in self.tax_tree.get_children():
            self.tax_tree.delete(item)
            
        def insert_children(parent_key, tree_parent_id):
            children = [(k, v) for k, v in self.clado_nodes.items() if v.get("parent") == parent_key]
            children.sort(key=lambda x: (x[1]["type"] == "species", x[1]["name"].lower()))
            for node_id, info in children:
                icon = "🧬" if info["type"] == "species" else "🌿"
                lat = f" ({info['latin']})" if info.get("latin") else ""
                item_id = self.tax_tree.insert(tree_parent_id, END, iid=node_id, text=f"{icon} {info['name']}{lat}", open=True)
                insert_children(node_id, item_id)
                
        insert_children(None, "")

    def add_node_popup(self, node_type):
        sel = self.tax_tree.selection()
        parent_id = sel[0] if sel else None
        if parent_id and self.clado_nodes[parent_id]["type"] == "species":
            showerror("Ошибка", "Нельзя добавить ветку внутрь конкретного вида! Выберите кладу или снимите выделение для создания корня.")
            return
            
        parent_name = self.clado_nodes[parent_id]["name"] if parent_id else "КОРЕНЬ ДРЕВА"
        title_str = "Добавить вид" if node_type == "species" else "Добавить кладу"
        
        popup = Toplevel(self.root)
        popup.title(f"{title_str} в «{parent_name}»")
        popup.geometry("420x320")
        popup.transient(self.root)
        popup.grab_set()
        
        ttk.Label(popup, text=f"Родительский таксон: {parent_name}", font=("Arial", 9, "bold")).pack(anchor=W, padx=12, pady=(10, 5))
        ttk.Label(popup, text="Название вида:" if node_type == "species" else "Название клады:").pack(anchor=W, padx=12)
        name_ent = ttk.Entry(popup)
        name_ent.pack(fill=X, padx=12, pady=2)
        name_ent.focus()
        
        lat_ent = None
        if node_type == "species":
            ttk.Label(popup, text="Латинское название (необязательно):").pack(anchor=W, padx=12, pady=(5, 0))
            lat_ent = ttk.Entry(popup)
            lat_ent.pack(fill=X, padx=12, pady=2)
            
        ttk.Label(popup, text="Синапоморфии / Особенности:").pack(anchor=W, padx=12, pady=(5, 0))
        notes_txt = Text(popup, height=5, wrap=WORD)
        notes_txt.pack(fill=BOTH, expand=True, padx=12, pady=4)
        
        def save_node():
            name = name_ent.get().strip()
            if not name:
                showerror("Ошибка", "Введите название!")
                return
            new_id = f"node_{random.randint(100000, 999999)}"
            self.clado_nodes[new_id] = {
                "parent": parent_id,
                "type": node_type,
                "name": name,
                "latin": lat_ent.get().strip() if lat_ent else "",
                "notes": notes_txt.get(1.0, END).strip()
            }
            self.save_taxonomy()
            self.refresh_taxonomy_tree()
            popup.destroy()
            
        ttk.Button(popup, text="💾 Добавить в древо", command=save_node, style="Mint.TButton").pack(pady=8)

    def on_taxon_selected(self, event):
        sel = self.tax_tree.selection()
        if not sel or sel[0] not in self.clado_nodes:
            return
        node_id = sel[0]
        info = self.clado_nodes[node_id]
        
        # Собираем полный эволюционный путь от корня до выбранного узла
        path, curr = [], node_id
        while curr and curr in self.clado_nodes:
            path.append(self.clado_nodes[curr]["name"])
            curr = self.clado_nodes[curr].get("parent")
        path_str = " → ".join(reversed(path))
        
        self.tax_display.delete(1.0, END)
        header = "ВИД" if info["type"] == "species" else "КЛАДА"
        lat = f" ({info['latin']})" if info.get("latin") else ""
        self.tax_display.insert(END, f"=== {header}: {info['name'].upper()}{lat} ===\n\n")
        self.tax_display.insert(END, f"Эволюционная линия:\n  {path_str}\n\n")
        self.tax_display.insert(END, f"--- ОПИСАНИЕ И СИНАПОМОРФИИ ---\n{info.get('notes') or 'Пока не заполнено.'}")

    def edit_taxon_note_popup(self):
        sel = self.tax_tree.selection()
        if not sel or sel[0] not in self.clado_nodes:
            showerror("Внимание", "Выберите кладу или вид в древе!")
            return
        node_id = sel[0]
        info = self.clado_nodes[node_id]
        
        popup = Toplevel(self.root)
        popup.title(f"Редактировать: {info['name']}")
        popup.geometry("420x300")
        popup.transient(self.root)
        popup.grab_set()
        
        txt = Text(popup, wrap=WORD, font=("Arial", 11))
        txt.pack(fill=BOTH, expand=True, padx=10, pady=10)
        txt.insert(END, info.get("notes", ""))
        
        def save_edit():
            self.clado_nodes[node_id]["notes"] = txt.get(1.0, END).strip()
            self.save_taxonomy()
            self.on_taxon_selected(None)
            popup.destroy()
            
        ttk.Button(popup, text="💾 Сохранить", command=save_edit, style="Mint.TButton").pack(pady=8)

    def delete_selected_taxon(self):
        sel = self.tax_tree.selection()
        if not sel or sel[0] not in self.clado_nodes:
            return
        node_id = sel[0]
        if askyesno("Удаление", f"Удалить «{self.clado_nodes[node_id]['name']}» и все вложенные ветви?"):
            to_delete = {node_id}
            added = True
            while added:
                added = False
                for k, v in self.clado_nodes.items():
                    if v.get("parent") in to_delete and k not in to_delete:
                        to_delete.add(k)
                        added = True
            for k in to_delete:
                del self.clado_nodes[k]
            self.tax_display.delete(1.0, END)
            self.save_taxonomy()
            self.refresh_taxonomy_tree()

    def send_taxon_to_board(self):
        content = self.tax_display.get(1.0, END).strip()
        if not content:
            showerror("Внимание", "Сначала выберите узел в древе!")
            return
        self.create_board_element(150, 150, "text", content)
        self.notebook.select(0)
        showinfo("Готово", "Карточка таксона добавлена на интерактивную доску!")

    def refresh_term_list(self):
        for item in self.terms_tree.get_children(): 
            self.terms_tree.delete(item)
            
        folder_nodes = {}
        
        for word in sorted(self.bio_dictionary.keys()):
            info = self.bio_dictionary[word]
            raw_cat = info.get("category", "Общее") if isinstance(info, dict) else "Общее"
            
            parts = [p.strip() for p in raw_cat.replace("\\", "/").split("/") if p.strip()]
            if not parts:
                parts = ["Общее"]
                
            parent_id = ""
            current_path = []
            
            for idx, part in enumerate(parts):
                current_path.append(part.lower())
                path_key = tuple(current_path)
                
                if path_key not in folder_nodes:
                    label = part.upper() if idx == 0 else part.capitalize()
                    node_id = self.terms_tree.insert(parent_id, END, text=label, open=True)
                    folder_nodes[path_key] = node_id
                    
                parent_id = folder_nodes[path_key]
                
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
        if askyesno("Подтверждение", f"Удалить термин '{word.capitalize()}'?"):
            del self.bio_dictionary[word]
            self.dict_display.delete(1.0, END)
            self.save_dictionary()
            self.refresh_term_list()
           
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
     
    def setup_trainer_tab(self, parent):
        """Настройка двухрежимного тренажёра (Простой и Сложный)"""
        self.load_custom_questions()
        
        mode_nb = ttk.Notebook(parent)
        mode_nb.pack(fill=BOTH, expand=True, padx=5, pady=5)
        
        # ==========================================================
        # РЕЖИМ 1: ПРОСТОЙ (Сопоставление терминов, определений и таксонов)
        # ==========================================================
        easy_tab = ttk.Frame(mode_nb)
        mode_nb.add(easy_tab, text="🟢 Простой режим (Сопоставление)")
        
        top_easy = ttk.Frame(easy_tab)
        top_easy.pack(fill=X, padx=10, pady=8)
        
        ttk.Label(top_easy, text="Тип задания:").pack(side=LEFT, padx=(0, 5))
        self.easy_mode_cb = ttk.Combobox(
            top_easy, 
            values=[
                "Термин → Определение", 
                "Определение → Термин", 
                "Таксоны → Распределить виды по группам"
            ], 
            state="readonly", 
            width=38
        )
        self.easy_mode_cb.current(0)
        self.easy_mode_cb.pack(side=LEFT, padx=5)
        
        ttk.Button(top_easy, text="🔄 Новая партия", command=self.generate_easy_round, style="Mint.TButton").pack(side=LEFT, padx=5)
        ttk.Button(top_easy, text="✅ Проверить ответы", command=self.check_easy_round, style="Orange.TButton").pack(side=RIGHT, padx=5)
        
        self.easy_score_lbl = ttk.Label(easy_tab, text="Серия правильных ответов: 0", font=("Arial", 10, "bold"))
        self.easy_score_lbl.pack(anchor=W, padx=12)
        self.easy_streak = 0
        
        self.easy_board = ttk.LabelFrame(easy_tab, text="Сопоставьте левую и правую колонки")
        self.easy_board.pack(fill=BOTH, expand=True, padx=10, pady=8)
        
        self.easy_pairs_widgets = [] # [(key_text, combobox_widget, correct_val)]
        
        # ==========================================================
        # РЕЖИМ 2: СЛОЖНЫЙ (Свои вопросы к терминам для повторения в мае)
        # ==========================================================
        hard_tab = ttk.Frame(mode_nb)
        mode_nb.add(hard_tab, text="🔴 Сложный режим (Свои вопросы)")
        
        hard_top = ttk.Frame(hard_tab)
        hard_top.pack(fill=X, padx=10, pady=8)
        
        ttk.Button(hard_top, text="➕ Создать вопрос к термину", command=self.add_custom_question_popup, style="Mint.TButton").pack(side=LEFT, padx=4)
        ttk.Button(hard_top, text="🎲 Случайный вопрос", command=self.next_hard_question, style="Orange.TButton").pack(side=LEFT, padx=4)
        ttk.Button(hard_top, text="🗑️ Удалить текущий вопрос", command=self.delete_current_hard_question, style="Gray.TButton").pack(side=RIGHT, padx=4)
        
        self.hard_counter_lbl = ttk.Label(hard_top, text=f"Всего вопросов в базе: {len(self.custom_questions)}")
        self.hard_counter_lbl.pack(side=RIGHT, padx=10)
        
        q_card = ttk.LabelFrame(hard_tab, text="Карточка проверки знаний")
        q_card.pack(fill=BOTH, expand=True, padx=10, pady=5)
        
        self.hard_term_lbl = ttk.Label(q_card, text="Термин: [Нажмите «Случайный вопрос»]", font=("Courier New", 13, "bold"))
        self.hard_term_lbl.pack(anchor=W, padx=10, pady=(10, 5))
        
        self.hard_q_text = Text(q_card, height=4, font=("Courier New", 13), wrap=WORD, state=DISABLED)
        self.hard_q_text.pack(fill=X, padx=10, pady=5)
        
        ttk.Label(q_card, text="Ваш ответ (по памяти):").pack(anchor=W, padx=10, pady=(5, 2))
        self.hard_user_ans = Text(q_card, height=4, font=("Courier New", 12), wrap=WORD)
        self.hard_user_ans.pack(fill=X, padx=10, pady=2)
        
        btn_reveal_row = ttk.Frame(q_card)
        btn_reveal_row.pack(fill=X, padx=10, pady=8)
        
        ttk.Button(btn_reveal_row, text="👁️ Показать эталонный ответ", command=self.reveal_hard_answer, style="Mint.TButton").pack(side=LEFT)
        
        self.hard_ref_ans = Text(q_card, height=5, font=("Courier New", 12, "italic"), wrap=WORD, state=DISABLED)
        self.hard_ref_ans.pack(fill=BOTH, expand=True, padx=10, pady=(2, 10))
        
        self.current_hard_idx = None
        self.root.after(300, self.generate_easy_round)
    # --- Логика ПРОСТОГО режима ---
    def generate_easy_round(self):
        for w in self.easy_board.winfo_children():
            w.destroy()
        self.easy_pairs_widgets.clear()
        
        mode = self.easy_mode_cb.get()
        
        if "Таксоны" in mode:
            # Собираем пары (Вид -> Его класс или тип)
            items = []
            for sp, info in self.bio_taxonomy.items():
                ranks = info.get("ranks", [])
                # Берем Класс (индекс 2) или Тип (индекс 1), если есть
                group = ranks[2] if len(ranks) > 2 and ranks[2] != "Не указано" else (ranks[1] if len(ranks) > 1 else "Неизвестно")
                items.append((sp, group))
            if len(items) < 2:
                ttk.Label(self.easy_board, text="Добавьте хотя бы 2 организма во вкладку «Систематика»!").pack(pady=20)
                return
            sample = random.sample(items, min(4, len(items)))
            options = sorted(list(set(x[1] for x in sample)))
        else:
            # Берем термины из словаря
            items = []
            for term, info in self.bio_dictionary.items():
                raw_def = info.get("definition", info) if isinstance(info, dict) else info
                # Убираем заголовок вида "ТЕРМИН [КАТЕГОРИЯ]:\n\n" для чистоты вопроса
                clean_def = raw_def.split(":\n\n", 1)[-1].strip()
                if len(clean_def) > 110:
                    clean_def = clean_def[:107] + "..."
                items.append((term.capitalize(), clean_def))
                
            if len(items) < 2:
                ttk.Label(self.easy_board, text="В словаре должно быть минимум 2 термина!").pack(pady=20)
                return
                
            sample = random.sample(items, min(4, len(items)))
            if mode == "Определение → Термин":
                sample = [(d, t) for t, d in sample]
            options = [x[1] for x in sample]
            random.shuffle(options)
            
        for idx, (left_text, correct_right) in enumerate(sample):
            row = ttk.Frame(self.easy_board)
            row.pack(fill=X, padx=10, pady=6)
            
            lbl = ttk.Label(row, text=f"{idx+1}. {left_text}", wraplength=420, justify=LEFT, font=("Arial", 10, "bold"))
            lbl.pack(side=LEFT, fill=X, expand=True, padx=(0, 10))
            
            cb = ttk.Combobox(row, values=options, state="readonly", width=48)
            cb.pack(side=RIGHT)
            self.easy_pairs_widgets.append((left_text, cb, correct_right))

    def check_easy_round(self):
        if not self.easy_pairs_widgets:
            return
        correct_count = 0
        total = len(self.easy_pairs_widgets)
        
        for left_txt, cb, right_ans in self.easy_pairs_widgets:
            if cb.get() == right_ans:
                correct_count += 1
                
        if correct_count == total:
            self.easy_streak += 1
            self.easy_score_lbl.config(text=f"Серия правильных ответов: {self.easy_streak} 🔥")
            showinfo("Идеально!", f"Все {total} из {total} сопоставлены верно! Генерирую новую партию...")
            self.generate_easy_round()
        else:
            self.easy_streak = 0
            self.easy_score_lbl.config(text="Серия правильных ответов: 0")
            showwarning("Есть ошибки", f"Верно: {correct_count} из {total}.\nПопробуйте поменять варианты в выпадающих списках!")
    # --- Логика СЛОЖНОГО режима (Октябрь -> Май) ---
    def load_custom_questions(self):
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        self.quiz_filename = os.path.join(base_dir, "bio_quiz.json")
        default_q = [
            {
                "term": "Эндодерма",
                "question": "В чём принципиальная разница между эндодермой в зоологии и эндодермой в ботанике (пояски Каспари)?",
                "answer": "В зоологии это внутренний зародышевый листок (даёт эпителий средней кишки), а в ботанике — внутренний слой первичной коры корня, регулирующий ток воды через пояски Каспари."
            }
        ]
        try:
            if os.path.exists(self.quiz_filename) and os.path.getsize(self.quiz_filename) > 0:
                with open(self.quiz_filename, "r", encoding="utf-8") as f:
                    self.custom_questions = json.load(f)
                return
        except Exception:
            pass
        self.custom_questions = default_q
        self.save_custom_questions()

    def save_custom_questions(self):
        try:
            with open(self.quiz_filename, "w", encoding="utf-8") as f:
                json.dump(self.custom_questions, f, ensure_ascii=False, indent=4)
            if hasattr(self, "hard_counter_lbl"):
                self.hard_counter_lbl.config(text=f"Всего вопросов в базе: {len(self.custom_questions)}")
        except Exception as e:
            showerror("Ошибка", f"Не удалось сохранить вопросы: {e}")

    def add_custom_question_popup(self):
        popup = Toplevel(self.root)
        popup.title("Новый вопрос для повторения")
        popup.geometry("460x420")
        popup.transient(self.root)
        popup.grab_set()
        
        ttk.Label(popup, text="К какому термину относится вопрос:").pack(anchor=W, padx=12, pady=(10, 2))
        term_cb = ttk.Combobox(popup, values=sorted([k.capitalize() for k in self.bio_dictionary.keys()]))
        term_cb.pack(fill=X, padx=12)
        if self.bio_dictionary:
            term_cb.current(0)
            
        ttk.Label(popup, text="Текст вопроса (формулируйте с подвохом!):").pack(anchor=W, padx=12, pady=(8, 2))
        q_txt = Text(popup, height=5, wrap=WORD, font=("Arial", 10))
        q_txt.pack(fill=X, padx=12)
        
        ttk.Label(popup, text="Примерный правильный ответ (для себя в мае):").pack(anchor=W, padx=12, pady=(8, 2))
        a_txt = Text(popup, height=6, wrap=WORD, font=("Arial", 10))
        a_txt.pack(fill=BOTH, expand=True, padx=12, pady=2)
        
        def save_q():
            t = term_cb.get().strip() or "Общий вопрос"
            q = q_txt.get(1.0, END).strip()
            a = a_txt.get(1.0, END).strip()
            if not q or not a:
                showerror("Ошибка", "Заполните и вопрос, и эталонный ответ!")
                return
            self.custom_questions.append({"term": t, "question": q, "answer": a})
            self.save_custom_questions()
            popup.destroy()
            showinfo("Сохранено", "Вопрос добавлен в архив! В мае пригодится.")
            
        ttk.Button(popup, text="💾 Сохранить вопрос", command=save_q, style="Mint.TButton").pack(pady=10)

    def next_hard_question(self):
        if not self.custom_questions:
            showerror("Пусто", "В базе пока нет ни одного вопроса. Нажмите «➕ Создать вопрос к термину»!")
            return
        self.current_hard_idx = random.randrange(len(self.custom_questions))
        item = self.custom_questions[self.current_hard_idx]
        
        self.hard_term_lbl.config(text=f"Вопрос №{self.current_hard_idx + 1} к термину «{item['term']}»:")
        
        self.hard_q_text.config(state=NORMAL)
        self.hard_q_text.delete(1.0, END)
        self.hard_q_text.insert(END, item["question"])
        self.hard_q_text.config(state=DISABLED)
        
        self.hard_user_ans.delete(1.0, END)
        
        self.hard_ref_ans.config(state=NORMAL)
        self.hard_ref_ans.delete(1.0, END)
        self.hard_ref_ans.config(state=DISABLED)

    def reveal_hard_answer(self):
        if self.current_hard_idx is None or self.current_hard_idx >= len(self.custom_questions):
            return
        ans = self.custom_questions[self.current_hard_idx]["answer"]
        self.hard_ref_ans.config(state=NORMAL)
        self.hard_ref_ans.delete(1.0, END)
        self.hard_ref_ans.insert(END, f"Эталонный ответ:\n{ans}")
        self.hard_ref_ans.config(state=DISABLED)

    def delete_current_hard_question(self):
        if self.current_hard_idx is None or not self.custom_questions:
            return
        if askyesno("Удаление", "Удалить этот вопрос из базы тренажёра?"):
            self.custom_questions.pop(self.current_hard_idx)
            self.current_hard_idx = None
            self.save_custom_questions()
            self.hard_term_lbl.config(text="Вопрос удалён.")
            self.hard_q_text.config(state=NORMAL)
            self.hard_q_text.delete(1.0, END)
            self.hard_q_text.config(state=DISABLED)
            self.hard_ref_ans.config(state=NORMAL)
            self.hard_ref_ans.delete(1.0, END)
            self.hard_ref_ans.config(state=DISABLED)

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
            self.board_zoom = 1.0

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
            "  • Virtual Galaxy\n\n"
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result, self.tax_display]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.seq_result, self.formula_display, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.tax_display, self.text_area, self.dict_display, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
            
            widgets = [self.file_preview, self.hard_q_text, self.hard_user_ans, self.hard_ref_ans, self.formula_display, self.seq_result, self.tax_display, self.text_area, self.cross_result, self.blood_result, self.calc_output, self.gamete_result, self.rafeno_result]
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
