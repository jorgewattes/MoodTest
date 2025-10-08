from __future__ import annotations
import ast
import base64
import io
import math
import operator
import os
import random
import re
import urllib.request
from datetime import datetime
from decimal import Decimal, ROUND_HALF_UP
import tkinter as tk
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from html import unescape
from html.parser import HTMLParser
from functools import lru_cache
from typing import Dict, List, Optional, Set, Tuple
from xml.sax.saxutils import escape

from tkinter import filedialog, messagebox, ttk
import xml.etree.ElementTree as ET

from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
from reportlab.lib.enums import TA_CENTER, TA_LEFT, TA_RIGHT
from reportlab.lib.units import cm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import (
    Flowable,
    Image,
    KeepTogether,
    PageBreak,
    Paragraph,
    SimpleDocTemplate,
    Spacer,
    Table,
    TableStyle,
)
# =====================================================
# AvaliaÃ§Ã£o segura de expressÃµes {= ... } (compatÃ­vel Moodle)
# =====================================================

_ALLOWED_OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
    ast.Pow: operator.pow,
    ast.USub: operator.neg,
    ast.UAdd: operator.pos,
}

_ALLOWED_FUNCS = {
    "sqrt": math.sqrt,
    "abs": abs,
    "sin": math.sin,
    "cos": math.cos,
    "tan": math.tan,
    "log": math.log,     # ln
    "log10": math.log10,
    "exp": math.exp,
}

_ALLOWED_CONSTS = {
    "pi": math.pi,
    "e": math.e,
}

def _eval_ast(node, context):
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (int, float)):
            return node.value
        raise ValueError("Constante nÃ£o numÃ©rica.")
    if isinstance(node, ast.Num):  # compat <3.8
        return node.n
    if isinstance(node, ast.BinOp):
        left = _eval_ast(node.left, context)
        right = _eval_ast(node.right, context)
        op = _ALLOWED_OPS.get(type(node.op))
        if op is None:
            raise ValueError("Operador nÃ£o permitido.")
        return op(left, right)
    if isinstance(node, ast.UnaryOp):
        op = _ALLOWED_OPS.get(type(node.op))
        if op is None:
            raise ValueError("Operador unÃ¡rio nÃ£o permitido.")
        return op(_eval_ast(node.operand, context))
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name) and node.func.id in _ALLOWED_FUNCS:
            fn = _ALLOWED_FUNCS[node.func.id]
            args = [_eval_ast(a, context) for a in node.args]
            if any(not isinstance(a, (int, float)) for a in args):
                raise ValueError("Argumento invÃ¡lido.")
            return fn(*args)
        raise ValueError("FunÃ§Ã£o nÃ£o permitida.")
    if isinstance(node, ast.Name):
        if node.id in context:
            return context[node.id]
        if node.id in _ALLOWED_CONSTS:
            return _ALLOWED_CONSTS[node.id]
        raise ValueError("Nome nÃ£o permitido.")
    raise ValueError("OperaÃ§Ã£o nÃ£o permitida.")

def _preprocess_expr(expr: str) -> str:
    """
    Normaliza expressÃµes estilo Moodle:
    - '^' -> '**'
    - 'ln(' -> 'log('
    - remove espaÃ§os
    """
    s = expr.strip()
    s = s.replace("^", "**")
    s = s.replace("ln(", "log(")
    s = re.sub(r"\s+", "", s)
    return s

def avaliar_expressao(expr: str, context: Optional[Dict[str, float]] = None) -> float:
    # a chamada externa jÃ¡ converte vÃ­rgula -> ponto; aqui sÃ³ normalizamos Moodle->Python
    expr_norm = _preprocess_expr(expr)
    tree = ast.parse(expr_norm, mode="eval")
    return _eval_ast(tree.body, context or {})

def formatar_numero_pt(x: float, casas: int) -> str:
    """Formata valor no padrão 1.000,00 e remove decimais nulos."""
    casas = max(0, int(casas))
    decimal_x = Decimal(str(x))
    unidade = Decimal("1").scaleb(-casas) if casas > 0 else Decimal("1")
    quantizado = decimal_x.quantize(unidade, rounding=ROUND_HALF_UP)

    if quantizado == quantizado.to_integral_value():
        inteiro = int(quantizado)
        return f"{inteiro:,}".replace(",", ".")

    formatado = format(quantizado, f",.{casas}f")
    return formatado.replace(",", "_").replace(".", ",").replace("_", ".")


_DECIMAL_ZERO_PATTERN = re.compile(r"(-?\d+(?:\.\d{3})*)(?:,0+)(?!\d)")


def remover_decimais_nulos(texto: str) -> str:
    """Remove sufixos como ,00 (ou ,000...) de números formatados."""
    if not texto:
        return texto
    return _DECIMAL_ZERO_PATTERN.sub(r"\1", texto)

_PLACEHOLDER_PATTERN = re.compile(r"\{([A-Za-z0-9_]+)\}")


def _extract_variable_names(expr: str) -> List[str]:
    expr_sanitized = _PLACEHOLDER_PATTERN.sub(lambda m: m.group(1), expr)
    try:
        tree = ast.parse(_preprocess_expr(expr_sanitized), mode="eval")
    except Exception:
        return []
    nomes: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id not in _ALLOWED_FUNCS and node.id not in _ALLOWED_CONSTS:
            nomes.append(node.id)
    return nomes


def avaliar_expressao_com_variaveis(expr: str, valores: Dict[str, DatasetValue]) -> Tuple[float, int]:
    usados = set()

    def _repl(m: re.Match[str]) -> str:
        nome = m.group(1)
        usados.add(nome)
        if nome not in valores:
            raise ValueError(f"Variável '{nome}' não encontrada.")
        return str(valores[nome].value)

    expr_normalizado = expr.replace(",", ".")
    expr_para_avaliacao = _PLACEHOLDER_PATTERN.sub(_repl, expr_normalizado)
    contexto = {k: v.value for k, v in valores.items()}
    resultado = avaliar_expressao(expr_para_avaliacao, context=contexto)
    usados.update(nome for nome in _extract_variable_names(expr) if nome in valores)
    casas = max((valores[nome].decimals for nome in usados if nome in valores), default=2)
    return resultado, casas


def contar_casas_decimais(valor_str: str) -> int:
    valor_str = (valor_str or "").strip()
    if not valor_str:
        return 0
    if "e" in valor_str.lower():
        base, _, expo = valor_str.lower().partition("e")
        try:
            expo_val = int(expo)
        except ValueError:
            expo_val = 0
        return max(contar_casas_decimais(base) - expo_val, 0)
    if "." in valor_str:
        _, decimais = valor_str.split(".", 1)
    elif "," in valor_str:
        _, decimais = valor_str.split(",", 1)
    else:
        return 0
    decimais = re.sub(r"[^0-9]", "", decimais)
    return len(decimais)


@dataclass(frozen=True)
class DatasetValue:
    raw: str
    value: float
    decimals: int


@dataclass
class ContentSegment:
    kind: str  # 'text' ou 'image'
    text: Optional[str] = None
    data: Optional[bytes] = None
    filename: Optional[str] = None
    mimetype: Optional[str] = None
    width: Optional[float] = None  # largura sugerida (points)
    height: Optional[float] = None  # altura sugerida (points)
    missing: bool = False  # indica falha ao carregar a imagem


PLACEHOLDER_REGEX = _PLACEHOLDER_PATTERN


FONT_FILE_CANDIDATES = [
    ("segoeui.ttf", "segoeuib.ttf"),
    ("segoeuil.ttf", "segoeui.ttf"),
    ("calibri.ttf", "calibrib.ttf"),
    ("DejaVuSans.ttf", "DejaVuSans-Bold.ttf"),
    ("arial.ttf", "arialbd.ttf"),
    ("seguiemj.ttf", "seguiemj.ttf"),
]

PX_TO_PT = 72.0 / 96.0
CM_TO_PT = 28.3464567
MM_TO_PT = 2.83464567
IN_TO_PT = 72.0
CSS_SIZE_PATTERN = re.compile(r"(?P<value>\d+(?:\.\d+)?)\s*(?P<unit>px|cm|mm|pt|in)?", re.IGNORECASE)
STYLE_DIMENSION_PATTERN = re.compile(r"(width|height)\s*:\s*([^;]+)", re.IGNORECASE)


def _css_size_to_points(value: Optional[str]) -> Optional[float]:
    if not value:
        return None
    match = CSS_SIZE_PATTERN.search(value)
    if not match:
        return None
    try:
        magnitude = float(match.group("value"))
    except (TypeError, ValueError):
        return None
    unit = (match.group("unit") or "px").lower()
    if unit == "px":
        return magnitude * PX_TO_PT
    if unit == "cm":
        return magnitude * CM_TO_PT
    if unit == "mm":
        return magnitude * MM_TO_PT
    if unit == "pt":
        return magnitude
    if unit == "in":
        return magnitude * IN_TO_PT
    return None


def _dimensions_from_attrs(attrs: Dict[str, Optional[str]]) -> Tuple[Optional[float], Optional[float]]:
    width_attr = attrs.get("width")
    height_attr = attrs.get("height")
    style_attr = attrs.get("style") or ""

    width = _css_size_to_points(width_attr)
    height = _css_size_to_points(height_attr)

    if style_attr:
        for prop, raw in STYLE_DIMENSION_PATTERN.findall(style_attr):
            prop_lower = prop.lower()
            points = _css_size_to_points(raw)
            if points is None:
                continue
            if prop_lower == "width" and width is None:
                width = points
            elif prop_lower == "height" and height is None:
                height = points
    return width, height


@lru_cache(maxsize=1)
def _font_search_dirs() -> List[Path]:
    candidates: List[Path] = []
    env_path = os.environ.get("MOODTEST_FONT_DIR")
    if env_path:
        candidates.append(Path(env_path))
    script_dir = Path(__file__).resolve().parent
    candidates.extend([script_dir, script_dir / "fonts"])
    if os.name == "nt":
        windir = os.environ.get("WINDIR", r"C:\Windows")
        candidates.append(Path(windir) / "Fonts")
    else:
        candidates.extend([
            Path("/usr/share/fonts"),
            Path("/usr/local/share/fonts"),
            Path.home() / ".fonts",
        ])
    return [p for p in candidates if p.exists()]


def _find_font_file(filename: str) -> Optional[Path]:
    if not filename:
        return None
    for directory in _font_search_dirs():
        candidate = directory / filename
        if candidate.exists():
            return candidate
    return None


PRIMARY_FONT_PATH: Optional[str] = None


def _register_primary_font() -> Tuple[str, str]:
    global PRIMARY_FONT_PATH
    registered = set(pdfmetrics.getRegisteredFontNames())
    regular_name = "MoodTestSans"
    bold_name = "MoodTestSans-Bold"
    for regular_file, bold_file in FONT_FILE_CANDIDATES:
        regular_path = _find_font_file(regular_file)
        if not regular_path:
            continue
        bold_path = _find_font_file(bold_file) or regular_path
        try:
            if regular_name not in registered:
                pdfmetrics.registerFont(TTFont(regular_name, str(regular_path)))
                registered.add(regular_name)
            if bold_name not in registered:
                pdfmetrics.registerFont(TTFont(bold_name, str(bold_path)))
                registered.add(bold_name)
            pdfmetrics.registerFontFamily(
                "MoodTestSans",
                normal=regular_name,
                bold=bold_name,
                italic=regular_name,
                boldItalic=bold_name,
            )
            PRIMARY_FONT_PATH = str(regular_path)
            return regular_name, bold_name
        except Exception:
            continue
    PRIMARY_FONT_PATH = None
    return "Helvetica", "Helvetica-Bold"


PRIMARY_FONT_NAME, PRIMARY_FONT_BOLD_NAME = _register_primary_font()



IMAGE_LINK_EXTENSIONS = {'.png', '.jpg', '.jpeg', '.gif', '.bmp', '.webp'}
IMAGE_URL_PATTERN = re.compile(
    r"(?P<url>https?://[^\s\"'<>]+?\.(?:png|jpe?g|gif|bmp|webp)(?:\?[^\s\"'<>]*)?)",
    re.IGNORECASE,
)
MAX_IMAGE_DOWNLOAD_BYTES = 12 * 1024 * 1024
IMAGE_DOWNLOAD_TIMEOUT = 8

_EXTENSION_MIME = {
    '.png': 'image/png',
    '.jpg': 'image/jpeg',
    '.jpeg': 'image/jpeg',
    '.gif': 'image/gif',
    '.bmp': 'image/bmp',
    '.webp': 'image/webp',
}


def _guess_mime_from_extension(path: str) -> str:
    ext = os.path.splitext(path.split('?', 1)[0])[1].lower()
    return _EXTENSION_MIME.get(ext, 'application/octet-stream')


def _download_image_from_url(url: str) -> Optional[Tuple[bytes, str]]:
    try:
        request = urllib.request.Request(url, headers={'User-Agent': 'MoodTest/1.0'})
        with urllib.request.urlopen(request, timeout=IMAGE_DOWNLOAD_TIMEOUT) as response:
            data = response.read(MAX_IMAGE_DOWNLOAD_BYTES + 1)
            if len(data) > MAX_IMAGE_DOWNLOAD_BYTES:
                return None
            mime = None
            if hasattr(response.headers, 'get_content_type'):
                mime = response.headers.get_content_type()
            if not mime:
                mime = response.headers.get('Content-Type')
            if mime:
                mime = mime.split(';', 1)[0].strip()
            if not mime or not mime.startswith('image/'):
                mime = _guess_mime_from_extension(url)
            return data, mime
    except Exception:
        return None



def _replace_calculated_blocks(texto: str, valores: Dict[str, DatasetValue]) -> str:
    if '{=' not in texto:
        return texto
    resultado: List[str] = []
    i = 0
    comprimento = len(texto)
    while i < comprimento:
        inicio = texto.find('{=', i)
        if inicio == -1:
            resultado.append(texto[i:])
            break
        resultado.append(texto[i:inicio])
        j = inicio + 2
        profundidade = 0
        while j < comprimento:
            char = texto[j]
            if char == '{':
                profundidade += 1
            elif char == '}':
                if profundidade == 0:
                    expr = texto[inicio + 2:j].strip()
                    try:
                        valor, _ = avaliar_expressao_com_variaveis(expr, valores)
                        resultado.append(formatar_numero_pt(valor, 2))
                    except Exception:
                        resultado.append(texto[inicio:j + 1])
                    i = j + 1
                    break
                profundidade -= 1
            j += 1
        else:
            resultado.append(texto[inicio:])
            i = comprimento
            break
    return remover_decimais_nulos(''.join(resultado))


class IndentedFlowable(Flowable):
    def __init__(self, flowable: Flowable, indent: float):
        super().__init__()
        self.flowable = flowable
        self.indent = indent

    def wrap(self, availWidth, availHeight):
        width, height = self.flowable.wrap(availWidth - self.indent, availHeight)
        return width + self.indent, height

    def draw(self):
        self.canv.saveState()
        self.canv.translate(self.indent, 0)
        self.flowable.drawOn(self.canv, 0, 0)
        self.canv.restoreState()


class StudentNameSetter(Flowable):
    """Flowable que agenda o nome do aluno para o cabeçalho."""

    def __init__(self, student_name: str):
        super().__init__()
        self.student_name = student_name

    def wrap(self, availWidth, availHeight):
        return 0, 0

    def draw(self):
        self.canv._pending_student_name = self.student_name
        doc = getattr(self.canv, "_doctemplate", None)
        if doc is not None:
            doc._pending_student_name = self.student_name


class StudentPageBreak(PageBreak):
    """PageBreak que já define o próximo aluno antes da nova página começar."""

    def __init__(self, next_student: str):
        super().__init__()
        self.next_student = next_student

    def draw(self):
        self.canv._pending_student_name = self.next_student
        doc = getattr(self.canv, "_doctemplate", None)
        if doc is not None:
            doc._pending_student_name = self.next_student
            doc._current_student_name = self.next_student
        self.canv._current_student_name = self.next_student
        super().draw()




def _create_pdf_styles():
    styles = getSampleStyleSheet()

    # Garante fontes Unicode para os estilos básicos
    for base_name in ("Normal", "BodyText"):
        if base_name in styles.byName:
            styles[base_name].fontName = PRIMARY_FONT_NAME
            styles[base_name].leading = max(styles[base_name].leading, 14)

    for heading_name in ("Heading1", "Heading2", "Heading3", "Title"):
        if heading_name in styles.byName:
            styles[heading_name].fontName = PRIMARY_FONT_BOLD_NAME
            styles[heading_name].leading = max(styles[heading_name].leading, 16)

    if 'QuestionTitle' in styles.byName:
        style = styles['QuestionTitle']
        style.fontName = PRIMARY_FONT_BOLD_NAME
        style.spaceBefore = 4
        style.spaceAfter = 4
        style.leading = max(style.leading, 16)
    else:
        styles.add(ParagraphStyle(
            'QuestionTitle',
            parent=styles['Heading3'],
            fontName=PRIMARY_FONT_BOLD_NAME,
            spaceBefore=4,
            spaceAfter=4,
            leading=max(styles['Heading3'].leading, 16),
        ))

    if 'SegmentText' in styles.byName:
        style = styles['SegmentText']
        style.fontName = PRIMARY_FONT_NAME
        style.spaceAfter = 4
        style.leading = max(style.leading, 14)
    else:
        styles.add(ParagraphStyle(
            'SegmentText',
            parent=styles['Normal'],
            fontName=PRIMARY_FONT_NAME,
            spaceAfter=4,
            leading=max(styles['Normal'].leading, 14),
        ))

    if 'AlternativeText' in styles.byName:
        style = styles['AlternativeText']
        style.fontName = PRIMARY_FONT_NAME
        style.leftIndent = max(style.leftIndent, 16)
        style.spaceAfter = 4
        style.leading = max(style.leading, 14)
    else:
        styles.add(ParagraphStyle(
            'AlternativeText',
            parent=styles['Normal'],
            fontName=PRIMARY_FONT_NAME,
            leftIndent=16,
            spaceAfter=4,
            leading=max(styles['Normal'].leading, 14),
        ))

    if 'AlternativeLabel' in styles.byName:
        style = styles['AlternativeLabel']
        style.fontName = PRIMARY_FONT_BOLD_NAME
        style.spaceAfter = 4
    else:
        styles.add(ParagraphStyle(
            'AlternativeLabel',
            parent=styles['Normal'],
            fontName=PRIMARY_FONT_BOLD_NAME,
            spaceAfter=4,
        ))

    if 'HeaderTitle' in styles.byName:
        style = styles['HeaderTitle']
        style.fontName = PRIMARY_FONT_BOLD_NAME
        style.alignment = TA_CENTER
        style.fontSize = max(style.fontSize, 13)
        style.leading = max(style.leading, 15)
        style.spaceAfter = 6
    else:
        styles.add(ParagraphStyle(
            'HeaderTitle',
            parent=styles['Heading2'],
            fontName=PRIMARY_FONT_BOLD_NAME,
            alignment=TA_CENTER,
            fontSize=13,
            leading=15,
            spaceAfter=6,
        ))

    for name in ('HeaderField', 'HeaderFieldSmall'):
        if name in styles.byName:
            style = styles[name]
            style.fontName = PRIMARY_FONT_NAME
            style.fontSize = 10
            style.leading = max(style.leading, 12)
            style.spaceAfter = 2
        else:
            styles.add(ParagraphStyle(
                name,
                parent=styles['Normal'],
                fontName=PRIMARY_FONT_NAME,
                fontSize=10,
                leading=12,
                spaceAfter=2,
            ))

    return styles

PDF_STYLES = _create_pdf_styles()
HEADER_BACKGROUND = colors.HexColor('#d7d7d7')
HEADER_BORDER_COLOR = colors.HexColor('#444444')
MAX_IMAGE_WIDTH = 8 * cm
MAX_IMAGE_HEIGHT = 8 * cm
HEADER_LOGO_MAX_WIDTH = 4.5 * cm
HEADER_LOGO_MAX_HEIGHT = 4.5 * cm
DEFAULT_LOGO_FILENAME = "logo.png"


@lru_cache(maxsize=1)
def _load_default_logo_bytes() -> Optional[bytes]:
    """Retorna o logo padrão (logo.png) se disponível na pasta do script."""
    logo_path = Path(__file__).resolve().parent / DEFAULT_LOGO_FILENAME
    try:
        data = logo_path.read_bytes()
    except FileNotFoundError:
        return None
    except OSError:
        return None
    return data or None


def _draw_student_name_header(canvas, doc):
    """Desenha o nome do aluno no topo de cada página."""
    pending = getattr(canvas, "_pending_student_name", None)
    if pending is None:
        pending = getattr(doc, "_pending_student_name", None)
    if pending:
        canvas._current_student_name = pending
        doc._current_student_name = pending
        canvas._pending_student_name = None
        doc._pending_student_name = None

    name = getattr(canvas, "_current_student_name", None)
    if not name:
        name = getattr(doc, "_current_student_name", None)
        if name:
            canvas._current_student_name = name
    if not name:
        return

    doc._current_student_name = name
    canvas.saveState()
    canvas.setFont(PRIMARY_FONT_NAME, 8)
    text = f"Aluno: {name}"
    x = doc.leftMargin
    y = doc.height + doc.bottomMargin + 6
    canvas.drawString(x, y, text)
    canvas.restoreState()


def _escape_paragraph_text(text: str) -> str:
    texto = (text or '').replace('\r\n', '\n').replace('\r', '\n')
    return escape(texto).replace('\n', '<br/>')





def _scale_image(image: Image, max_width: float, max_height: float) -> Image:
    if not max_width or not max_height:
        return image
    width = image.drawWidth
    height = image.drawHeight
    scale = min(1.0, max_width / width if width else 1.0, max_height / height if height else 1.0)
    if scale < 1.0:
        image.drawWidth = width * scale
        image.drawHeight = height * scale
    return image


def _make_image_flowable(
    data: bytes,
    *,
    indent: float = 0.0,
    max_width: Optional[float] = MAX_IMAGE_WIDTH,
    max_height: Optional[float] = MAX_IMAGE_HEIGHT,
    width: Optional[float] = None,
    height: Optional[float] = None,
) -> Flowable:
    img = Image(io.BytesIO(data))
    img.hAlign = "CENTER"

    if width or height:
        original_width = img.drawWidth or 1.0
        original_height = img.drawHeight or 1.0
        if width and height:
            img.drawWidth = width
            img.drawHeight = height
        elif width:
            scale = width / original_width
            img.drawWidth = width
            img.drawHeight = original_height * scale
        elif height:
            scale = height / original_height
            img.drawHeight = height
            img.drawWidth = original_width * scale
    else:
        img = _scale_image(img, max_width or MAX_IMAGE_WIDTH, max_height or MAX_IMAGE_HEIGHT)

    return img


def _segments_to_flowables(segments: List[ContentSegment], *, text_style: str, indent_for_images: float = 0.0) -> List[Flowable]:
    flowables: List[Flowable] = []
    for seg in segments:
        if seg.kind == 'text':
            content = _escape_paragraph_text(seg.text or '')
            flowables.append(Paragraph(content, PDF_STYLES[text_style]))
        elif seg.kind == "image":
            if seg.data:
                flowables.append(
                    _make_image_flowable(
                        seg.data,
                        indent=indent_for_images,
                        width=seg.width,
                        height=seg.height,
                    )
                )
            elif seg.text:
                flowables.append(Paragraph(_escape_paragraph_text(seg.text), PDF_STYLES[text_style]))
    return flowables


def _render_alternative(letter: str, segments: List[ContentSegment]) -> Flowable:
    indent = PDF_STYLES['AlternativeText'].leftIndent
    items: List[Flowable] = []
    first_text = True
    for seg in segments:
        if seg.kind == "text":
            txt = _escape_paragraph_text(seg.text or "")
            if first_text:
                items.append(Paragraph(f"<b>({letter})</b> {txt}", PDF_STYLES["AlternativeText"]))
                first_text = False
            else:
                items.append(Paragraph(txt, PDF_STYLES["AlternativeText"]))
        elif seg.kind == "image":
            if first_text:
                items.append(Paragraph(f"<b>({letter})</b>", PDF_STYLES["AlternativeLabel"]))
                first_text = False
            if seg.data:
                items.append(
                    _make_image_flowable(
                        seg.data,
                        width=seg.width,
                        height=seg.height,
                    )
                )
            elif seg.text:
                items.append(Paragraph(_escape_paragraph_text(seg.text), PDF_STYLES["AlternativeText"]))
    if first_text:
        items.append(Paragraph(f"<b>({letter})</b>", PDF_STYLES['AlternativeLabel']))
    items.append(Spacer(1, 2))
    return KeepTogether(items)




def _render_question_block(numero: int, questao: Dict) -> List[Flowable]:
    bloco: List[Flowable] = [
        Paragraph(f"Questão {numero}", PDF_STYLES['QuestionTitle'])
    ]
    bloco.extend(_segments_to_flowables(questao['enunciado'], text_style='SegmentText'))
    letras = letters_for(len(questao['alternativas']))
    for letra, alternativa in zip(letras, questao['alternativas']):
        bloco.append(_render_alternative(letra, alternativa))
    return bloco



def _build_header_flow(aluno: str, header_info: Dict[str, object]) -> List[Flowable]:
    info = dict(header_info or {}) if isinstance(header_info, dict) else {}

    def _field(label: str, *, key: Optional[str] = None, value: Optional[str] = None, default: str = '', small: bool = False) -> Paragraph:
        raw = value if value is not None else info.get(key or '', '')
        if isinstance(raw, (bytes, bytearray)):
            raw = ''
        text_value = str(raw).strip() if isinstance(raw, str) else (str(raw).strip() if raw is not None else '')
        if not text_value and default:
            text_value = default
        style_name = 'HeaderFieldSmall' if small else 'HeaderField'
        return Paragraph(f"<b>{escape(label)}:</b> {escape(text_value)}", PDF_STYLES[style_name])

    instituicao = str(info.get('instituicao', '')).strip()
    if not instituicao:
        instituicao = 'INSTITUTO FEDERAL DE EDUCAÇÃO, CIÊNCIA E TECNOLOGIA'
    title_para = Paragraph(f"<b>{escape(instituicao)}</b>", PDF_STYLES['HeaderTitle'])

    blank_small = Paragraph(' ', PDF_STYLES['HeaderFieldSmall'])

    detalhe_linhas = [
        [title_para, blank_small, blank_small],
        [
            _field('Disciplina', key='disciplina'),
            blank_small,
            _field('Etapa', key='etapa', default='____', small=True),
        ],
        [
            _field('Curso', key='curso'),
            blank_small,
            _field('Peso', key='peso', default='____', small=True),
        ],
        [
            _field('Professor', key='professor'),
            _field('Data', key='data', default='____/____/____', small=True),
            _field('Pontos', key='pontos', default='____', small=True),
        ],
        [
            _field('Aluno', value=aluno),
            blank_small,
            _field('Nota', key='nota', default='____', small=True),
        ],
    ]

    detalhes = Table(detalhe_linhas)
    detalhes.setStyle(TableStyle([
        ('SPAN', (0, 0), (2, 0)),
        ('SPAN', (0, 1), (1, 1)),
        ('SPAN', (0, 2), (1, 2)),
        ('SPAN', (0, 4), (1, 4)),
        ('BACKGROUND', (0, 0), (-1, -1), HEADER_BACKGROUND),
        ('BOX', (0, 0), (-1, -1), 1, HEADER_BORDER_COLOR),
        ('INNERGRID', (0, 1), (-1, -1), 0.6, HEADER_BORDER_COLOR),
        ('VALIGN', (0, 0), (-1, -1), 'MIDDLE'),
        ('LEFTPADDING', (0, 0), (-1, -1), 6),
        ('RIGHTPADDING', (0, 0), (-1, -1), 6),
        ('TOPPADDING', (0, 0), (-1, -1), 4),
        ('BOTTOMPADDING', (0, 0), (-1, -1), 4),
    ]))

    logo_bytes = info.get('logo_bytes') if isinstance(info.get('logo_bytes'), (bytes, bytearray)) else None
    if not logo_bytes:
        logo_bytes = _load_default_logo_bytes()
    if logo_bytes:
        logo = _make_image_flowable(logo_bytes, max_width=HEADER_LOGO_MAX_WIDTH, max_height=HEADER_LOGO_MAX_HEIGHT)
    else:
        logo = Spacer(HEADER_LOGO_MAX_WIDTH, HEADER_LOGO_MAX_HEIGHT)

    cabecalho = Table(
        [[logo, detalhes]],
        colWidths=[HEADER_LOGO_MAX_WIDTH + 0.5 * cm, None],
        style=TableStyle([
            ('VALIGN', (0, 0), (-1, -1), 'TOP'),
            ('LEFTPADDING', (0, 0), (-1, -1), 6),
            ('RIGHTPADDING', (0, 0), (-1, -1), 6),
            ('TOPPADDING', (0, 0), (-1, -1), 6),
            ('BOTTOMPADDING', (0, 0), (-1, -1), 6),
            ('BACKGROUND', (0, 0), (-1, -1), HEADER_BACKGROUND),
            ('BOX', (0, 0), (-1, -1), 1, HEADER_BORDER_COLOR),
        ]),
    )

    return [KeepTogether([cabecalho]), Spacer(1, 12)]



# =====================================================
# Utilidades
# =====================================================

def letters_for(n: int):
    """Gera letras a, b, c, ... atÃ© n itens (suporta > 26 com aa, ab, ...)."""
    letters = []
    i = 0
    while len(letters) < n:
        s = ""
        k = i
        while True:
            s = chr(97 + (k % 26)) + s
            k = k // 26 - 1
            if k < 0:
                break
        letters.append(s)
        i += 1
    return letters

def add_blank_answer_tables(flow, num_q, title="Gabarito (preencha)", styles=None):
    """Adiciona tabelas vazias para gabarito em blocos de atÃ© 15 questÃµes."""
    styles = styles or PDF_STYLES
    flow.append(Paragraph(title, styles["Heading2"]))
    block = 15
    start = 1
    while start <= num_q:
        end = min(start + block - 1, num_q)
        headers = [f"Q{int(i):02d}" for i in range(start, end + 1)]
        row_empty = [""] * len(headers)
        data = [headers, row_empty]
        table = Table(data)
        table.setStyle(TableStyle([
            ("GRID", (0, 0), (-1, -1), 0.75, colors.black),
            ("BACKGROUND", (0, 0), (-1, 0), colors.lightgrey),
            ("ALIGN", (0, 0), (-1, -1), "CENTER"),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("BOTTOMPADDING", (0, 1), (-1, 1), 10),
        ]))
        flow.append(table)
        flow.append(Spacer(1, 8))
        start = end + 1
    flow.append(Spacer(1, 8))

# =====================================================
# Classes de domÃ­nio
# =====================================================

class Dataset:
    def __init__(self, name: str, values: List[DatasetValue]):
        self.name = name
        self.values = values

    def sample(self) -> DatasetValue:
        return random.choice(self.values)

class Question:
    """
    Representa tanto calculatedmulti quanto multichoice.
    Para multichoice, datasets permanece {} (vazio).
    """

    def __init__(self, categoria, nome, enunciado, respostas, datasets, corretas):
        self.categoria = categoria
        self.nome = nome
        self.enunciado = enunciado            # List[ContentSegment]
        self.respostas = respostas            # List[List[ContentSegment]]
        self.datasets = datasets              # dict nome->Dataset (vazio para multichoice)
        self.corretas = corretas              # índices das corretas (todas com fraction > 0)

    def _iter_all_segments(self):
        for seg in self.enunciado:
            yield seg
        for alternativa in self.respostas:
            for seg in alternativa:
                yield seg

    def missing_image_descriptions(self) -> List[str]:
        faltantes: List[str] = []
        for seg in self._iter_all_segments():
            if seg.kind == "image" and (seg.missing or not seg.data):
                descricao = seg.text or seg.filename or "imagem sem nome"
                faltantes.append(descricao)
        return faltantes

    def has_missing_images(self) -> bool:
        return bool(self.missing_image_descriptions())

    def instantiate(self):
        valores = {k: ds.sample() for k, ds in self.datasets.items()}
        enunciado_render = self._render_segments(self.enunciado, valores)
        alternativas_render = [self._render_segments(seg, valores) for seg in self.respostas]

        enumeradas = list(enumerate(alternativas_render))
        random.shuffle(enumeradas)
        alternativas_emb = [alt for _, alt in enumeradas]
        corretas_emb = [idx for idx, (orig_idx, _) in enumerate(enumeradas) if orig_idx in self.corretas]

        return {
            "nome": self.nome,
            "enunciado": enunciado_render,
            "alternativas": alternativas_emb,
            "corretas": corretas_emb,
        }

    def _render_segments(self, segments: List[ContentSegment], valores: Dict[str, DatasetValue]) -> List[ContentSegment]:
        processados: List[ContentSegment] = []
        for seg in segments:
            if seg.kind == "text":
                texto = self._processar_texto(seg.text or "", valores)
                if texto:
                    processados.append(ContentSegment(kind="text", text=texto))
            elif seg.kind == "image":
                processados.append(
                    ContentSegment(
                        kind="image",
                        data=seg.data,
                        filename=seg.filename,
                        mimetype=seg.mimetype,
                        text=seg.text,
                        width=seg.width,
                        height=seg.height,
                        missing=seg.missing or not bool(seg.data),
                    )
                )
        return processados or [ContentSegment(kind="text", text="")]

    def _processar_texto(self, texto: str, valores: Dict[str, DatasetValue]) -> str:
        texto = texto or ""
        texto = texto.replace(r"\(", "").replace(r"\)", "")
        texto = texto.replace(r"\Omega", "Ω")
        texto = texto.replace(r"\omega", "ω")
        texto = texto.replace(r"\ohm", "Ω")
        texto = _replace_calculated_blocks(texto, valores)

        def _substituir(match: re.Match[str]) -> str:
            nome = match.group(1)
            if nome in valores:
                ds = valores[nome]
                return formatar_numero_pt(ds.value, 2)
            return match.group(0)

        texto = PLACEHOLDER_REGEX.sub(_substituir, texto)
        texto = remover_decimais_nulos(texto)
        return texto.strip()



class Exam:
    def __init__(self, aluno: str, questoes: List[Dict], header_info: Optional[Dict[str, object]] = None):
        self.aluno = aluno
        self.questoes = questoes
        self.header_info = header_info or {}

    def _story(self) -> List[Flowable]:
        story: List[Flowable] = [StudentNameSetter(self.aluno)]
        story.extend(_build_header_flow(self.aluno, self.header_info))
        story.append(Paragraph(f"Prova de {escape(self.aluno)}", PDF_STYLES['Heading1']))
        story.append(Spacer(1, 6))
        add_blank_answer_tables(story, len(self.questoes), styles=PDF_STYLES)
        story.append(Spacer(1, 6))
        for idx, questao in enumerate(self.questoes, 1):
            story.extend(_render_question_block(idx, questao))
            if idx < len(self.questoes):
                story.append(Spacer(1, PDF_STYLES['Normal'].leading))
        return story

    def export_pdf(self, path: str) -> None:
        path = str(path)
        doc = SimpleDocTemplate(
            path,
            pagesize=A4,
            leftMargin=2 * cm,
            rightMargin=2 * cm,
            topMargin=2 * cm,
            bottomMargin=2 * cm,
        )
        story = self._story()
        doc._pending_student_name = self.aluno
        doc._current_student_name = self.aluno
        doc.build(
            story,
            onFirstPage=_draw_student_name_header,
            onLaterPages=_draw_student_name_header,
        )


# =====================================================
# Parsing do XML de export do Moodle (calculatedmulti + multichoice)
# =====================================================

def _collect_files(node) -> Dict[str, Dict[str, bytes]]:
    arquivos: Dict[str, Dict[str, bytes]] = {}
    if node is None:
        return arquivos
    for fnode in node.findall("file"):
        data_txt = (fnode.text or "").strip()
        if not data_txt:
            continue
        try:
            data = base64.b64decode(data_txt)
        except Exception:
            continue
        nome = fnode.attrib.get("name") or ""
        caminho = fnode.attrib.get("path", "") or ""
        chave = f"{caminho}/{nome}".replace("//", "/").strip("/")
        mimetype = fnode.attrib.get("mimeType") or fnode.attrib.get("mimetype")
        entry = {"data": data, "name": nome, "mimetype": mimetype}
        if chave:
            arquivos[chave] = entry
        if nome and nome not in arquivos:
            arquivos[nome] = entry
    return arquivos


class MoodleHTMLParser(HTMLParser):
    BLOCK_TAGS = {"p", "div", "section", "article", "h1", "h2", "h3", "h4", "table", "tr"}

    def __init__(self, files: Dict[str, Dict[str, bytes]]):
        super().__init__()
        self.files = files or {}
        self.segments: List[ContentSegment] = []
        self._buffer: List[str] = []
        self._in_li = False
        self._link_image_cache: Dict[str, Optional[ContentSegment]] = {}

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        if tag in self.BLOCK_TAGS:
            self._ensure_newline()
        elif tag == "br":
            self._buffer.append("\n")
        elif tag == "li":
            self._ensure_newline()
            self._buffer.append("- ")
            self._in_li = True
        elif tag == "img":
            self._emit_text()
            attrs_dict = {k.lower(): v for k, v in attrs}
            segment = self._resolve_image(attrs_dict.get("src", ""), attrs_dict.get("alt"), attrs_dict)
            if segment:
                self.segments.append(segment)
        else:
            # tags como <span>, <strong> etc. sÃ£o tratadas como texto simples
            pass

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag in self.BLOCK_TAGS:
            self._ensure_newline()
        elif tag == "li":
            self._in_li = False
            self._ensure_newline()

    def handle_startendtag(self, tag, attrs):
        tag = tag.lower()
        if tag == "br":
            self._buffer.append("\n")
        elif tag == "img":
            self.handle_starttag(tag, attrs)

    def handle_data(self, data):
        if not data:
            return
        self._buffer.append(data)

    def handle_entityref(self, name):
        self._buffer.append(unescape(f"&{name};"))

    def handle_charref(self, name):
        self._buffer.append(unescape(f"&#{name};"))

    def close(self):
        super().close()
        self._emit_text()

    def _ensure_newline(self):
        if self._buffer and not self._buffer[-1].endswith("\n"):
            self._buffer.append("\n")



    def _emit_text(self):
        if not self._buffer:
            return
        raw_text = ''.join(self._buffer)
        self._buffer.clear()
        cleaned = unescape(raw_text).replace('\r', '').replace('\xa0', ' ')
        cleaned = re.sub(r"\n{3,}", "\n\n", cleaned)
        cleaned = cleaned.strip("\n")
        if not cleaned:
            return
        for segment in self._split_text_for_image_links(cleaned):
            if segment.kind == "text":
                if segment.text:
                    self.segments.append(ContentSegment(kind="text", text=segment.text))
            else:
                self.segments.append(segment)

    def _split_text_for_image_links(self, text: str) -> List[ContentSegment]:
        if not text:
            return []
        segments: List[ContentSegment] = []
        last = 0
        for match in IMAGE_URL_PATTERN.finditer(text):
            start, end = match.span('url')
            prefix = text[last:start]
            if prefix:
                segments.append(ContentSegment(kind='text', text=prefix))
            url = match.group('url')
            linked = self._segment_from_link(url)
            if linked:
                segments.append(linked)
            else:
                segments.append(ContentSegment(kind='text', text=url))
            last = end
        suffix = text[last:]
        if suffix:
            segments.append(ContentSegment(kind='text', text=suffix))
        return segments

    def _segment_from_link(self, url: str) -> Optional[ContentSegment]:
        clean_url = (url or '').strip()
        if not clean_url or not self._is_supported_image_link(clean_url):
            return None
        cached = self._link_image_cache.get(clean_url)
        if cached is not None:
            return cached
        downloaded = _download_image_from_url(clean_url)
        if not downloaded:
            self._link_image_cache[clean_url] = None
            return None
        data, mime = downloaded
        filename = os.path.basename(clean_url.split('?', 1)[0]) or 'link_image'
        segment = ContentSegment(kind='image', data=data, filename=filename, mimetype=mime)
        self._link_image_cache[clean_url] = segment
        return segment

    def _is_supported_image_link(self, url: str) -> bool:
        lowered = url.lower()
        if not lowered.startswith(('http://', 'https://')):
            return False
        ext = os.path.splitext(url.split('?', 1)[0])[1].lower()
        return ext in IMAGE_LINK_EXTENSIONS

    def _resolve_image(
        self,
        src: str,
        alt: Optional[str],
        attrs: Optional[Dict[str, Optional[str]]] = None,
    ):
        attrs = attrs or {}
        alt_text = (alt or "").strip()
        width, height = _dimensions_from_attrs(attrs)

        if not src:
            return (
                ContentSegment(
                    kind="image",
                    text=alt_text or "",
                    width=width,
                    height=height,
                    missing=True,
                )
                if alt_text
                else None
            )

        src = src.strip()
        if not src:
            return (
                ContentSegment(
                    kind="image",
                    text=alt_text or "",
                    width=width,
                    height=height,
                    missing=True,
                )
                if alt_text
                else None
            )

        def _segment_from_entry(entry: Optional[Dict[str, object]], fallback_name: str) -> Optional[ContentSegment]:
            if not entry:
                return None
            data = entry.get("data")
            filename = entry.get("name") or fallback_name or "image"
            mimetype = entry.get("mimetype")
            return ContentSegment(
                kind="image",
                data=data if isinstance(data, (bytes, bytearray)) else None,
                filename=filename,
                mimetype=mimetype if isinstance(mimetype, str) else None,
                text=alt_text or filename,
                width=width,
                height=height,
                missing=not isinstance(data, (bytes, bytearray)),
            )

        def _missing_segment(fallback: str) -> ContentSegment:
            return ContentSegment(
                kind="image",
                text=alt_text or fallback,
                filename=fallback or None,
                width=width,
                height=height,
                missing=True,
            )

        if src.startswith("data:"):
            header, _, payload = src.partition(",")
            if ";base64" in header and payload:
                try:
                    data = base64.b64decode(payload)
                except Exception:
                    data = None
                mime = header.split(";", 1)[0].split(":", 1)[-1] if ":" in header else None
                ext = (mime.split("/", 1)[-1] if mime and "/" in mime else "img") or "img"
                filename = f"inline_image.{ext}"
                if data:
                    return ContentSegment(
                        kind="image",
                        data=data,
                        filename=filename,
                        mimetype=mime,
                        text=alt_text or filename,
                        width=width,
                        height=height,
                    )
            return _missing_segment("inline_image")

        normalized = src.replace("@@PLUGINFILE@@", "").lstrip("/")
        normalized = normalized.split("?", 1)[0]
        base_name = os.path.basename(normalized.split("/", 1)[-1]) or os.path.basename(src.split("?", 1)[0])

        file_entry = None
        for key in (
            normalized,
            base_name,
            src.split("?", 1)[0],
        ):
            if key in self.files:
                file_entry = self.files[key]
                break
        if file_entry:
            segment = _segment_from_entry(file_entry, base_name)
            if segment:
                return segment

        if src.lower().startswith(("http://", "https://")):
            linked = self._segment_from_link(src)
            if linked:
                return ContentSegment(
                    kind="image",
                    data=linked.data,
                    filename=linked.filename,
                    mimetype=linked.mimetype,
                    text=alt_text or linked.filename or src,
                    width=width or linked.width,
                    height=height or linked.height,
                    missing=linked.missing,
                )
            return _missing_segment(base_name or src)

        if "@@PLUGINFILE@@" in src:
            return _missing_segment(base_name or src)

        local_entry = _segment_from_entry(self.files.get(src), base_name)
        if local_entry:
            return local_entry

        return _missing_segment(base_name or src)
def parse_html_to_segments(html: Optional[str], files: Optional[Dict[str, Dict[str, bytes]]]) -> List[ContentSegment]:
    if not html:
        return []
    parser = MoodleHTMLParser(files or {})
    parser.feed(html)
    parser.close()
    segmentos: List[ContentSegment] = []
    for segment in parser.segments:
        if segment.kind == "text":
            bruto = segment.text or ""
            if bruto.strip():
                segmentos.append(ContentSegment(kind="text", text=bruto.strip("\n")))
        else:
            segmentos.append(segment)
    return segmentos


def _parse_correct_indices(respostas_nodes):
    """
    Recebe <answer ... fraction="..."> e retorna os Ã­ndices com fraÃ§Ã£o > 0.
    Em calculatedmulti geralmente sÃ³ a correta tem 100.
    Em multichoice pode haver mÃºltiplas corretas (fraÃ§Ãµes positivas).
    """
    corretas = []
    for i, ans in enumerate(respostas_nodes):
        frac = ans.attrib.get("fraction", "0").strip()
        try:
            v = float(frac)
        except ValueError:
            v = 0.0
        if v > 0:
            corretas.append(i)
    return corretas

def carregar_questoes(xml_path, categoria_override=None):
    tree = ET.parse(xml_path)
    root = tree.getroot()
    questoes = []
    for q in root.findall("question"):
        qtype = q.attrib.get("type", "")
        if qtype not in ("calculatedmulti", "multichoice"):
            continue

        cat = categoria_override or (
            q.find("category").find("text").text if q.find("category") is not None else "Sem categoria"
        )
        nome = q.find("name").find("text").text if q.find("name") is not None else "Sem título"

        qtext_node = q.find("questiontext")
        qtext_content = (qtext_node.find("text").text if qtext_node is not None and qtext_node.find("text") is not None else "")
        enunciado = parse_html_to_segments(qtext_content, _collect_files(qtext_node))

        respostas_nodes = q.findall("answer")
        respostas = []
        for ans in respostas_nodes:
            ans_text_node = ans.find("text")
            ans_raw = ans_text_node.text if ans_text_node is not None else ""
            respostas.append(parse_html_to_segments(ans_raw, _collect_files(ans)))

        corretas = _parse_correct_indices(respostas_nodes)

        datasets = {}
        if qtype == "calculatedmulti":
            ds_defs = q.find("dataset_definitions")
            if ds_defs is not None:
                for d in ds_defs.findall("dataset_definition"):
                    name_node = d.find("name")
                    nome_dataset = name_node.find("text").text if name_node is not None and name_node.find("text") is not None else ""
                    if not nome_dataset:
                        continue
                    items_parent = d.find("dataset_items")
                    valores: List[DatasetValue] = []
                    if items_parent is not None:
                        for item in items_parent.findall("dataset_item"):
                            val_node = item.find("value")
                            if val_node is None or val_node.text is None:
                                continue
                            raw_val = val_node.text.strip()
                            if not raw_val:
                                continue
                            try:
                                valor_float = float(raw_val.replace(",", "."))
                            except ValueError:
                                continue
                            casas = contar_casas_decimais(raw_val)
                            valores.append(DatasetValue(raw=raw_val, value=valor_float, decimals=casas))
                    if valores:
                        datasets[nome_dataset] = Dataset(nome_dataset, valores)

        questoes.append(Question(cat, nome, enunciado, respostas, datasets, corretas))

    return questoes


# =====================================================
# Gabarito (tabela)
# =====================================================

def indices_para_letras(indices):
    if not indices:
        return "-"
    all_letters = letters_for(max(indices) + 1)
    return "/".join([all_letters[i] for i in indices])

def exportar_gabarito_pdf(exames, path):
    if not exames:
        return
    path = str(path)
    max_q = max(len(e.questoes) for e in exames)
    headers = ["Aluno"] + [f"Q{i}" for i in range(1, max_q + 1)]
    data = [headers]
    for e in exames:
        row = [e.aluno]
        for i in range(max_q):
            if i < len(e.questoes):
                row.append(indices_para_letras(e.questoes[i]["corretas"]))
            else:
                row.append("")
        row = [str(c) for c in row]
        data.append(row)

    doc = SimpleDocTemplate(path)
    styles = getSampleStyleSheet()
    flow = [Paragraph("Gabarito Consolidado", styles["Heading1"]), Spacer(1, 12)]
    table = Table(data, repeatRows=1)
    table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), colors.lightgrey),
        ("TEXTCOLOR", (0, 0), (-1, 0), colors.black),
        ("ALIGN", (0, 0), (-1, -1), "CENTER"),
        ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
        ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.whitesmoke, colors.white]),
        ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
        ("TOPPADDING", (0, 0), (-1, -1), 4),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
    ]))
    flow.append(table)
    doc.build(flow)

# =====================================================
# Interface Tkinter
# =====================================================

APP_BG = "#f5f7fb"
CARD_BG = "#ffffff"
ACCENT_COLOR = "#1f6feb"
TEXT_COLOR = "#2c3e50"
BORDER_COLOR = "#d7deeb"
ENTRY_BG = "#f9fbff"


class ScrollableFrame(tk.Frame):
    def __init__(self, master, height=200, bg=CARD_BG, *args, **kwargs):
        super().__init__(master, bg=bg, *args, **kwargs)
        canvas = tk.Canvas(self, height=height, bg=bg, highlightthickness=0, bd=0)
        vsb = tk.Scrollbar(self, orient="vertical", command=canvas.yview)
        self.inner = tk.Frame(canvas, bg=bg)
        self.inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=self.inner, anchor="nw")
        canvas.configure(yscrollcommand=vsb.set)
        canvas.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")

class App:
    def __init__(self, root):
        self.root = root
        self.root.title("Gerador de Provas Moodle")
        self.root.geometry("860x720")
        self.root.minsize(820, 680)

        self.alunos = []
        self.questoes = []
        self.plan_entries = {}  # cat -> Entry
        self.categorias_counts = defaultdict(int)
        self.categorias_plan: List[str] = []
        self.categorias_excluidas: Set[str] = set()
        self.header_vars = {
            "instituicao": tk.StringVar(value='INSTITUTO FEDERAL DE EDUCAÇÃO, CIÊNCIA E TECNOLOGIA'),
            "disciplina": tk.StringVar(),
            "curso": tk.StringVar(),
            "professor": tk.StringVar(),
            "data": tk.StringVar(),
            "etapa": tk.StringVar(),
            "peso": tk.StringVar(),
            "pontos": tk.StringVar(),
            "nota": tk.StringVar(),
        }
        self.logo_path: Optional[str] = None
        self.logo_data: Optional[bytes] = None
        default_logo_label = f"{DEFAULT_LOGO_FILENAME} (padrão)" if _load_default_logo_bytes() else "(nenhum)"
        self.logo_name_var = tk.StringVar(value=default_logo_label)

        self.root.configure(bg=APP_BG)
        self.root.option_add("*Font", "{Segoe UI} 10")
        self.root.option_add("*Label.Foreground", TEXT_COLOR)
        self.root.option_add("*Label.Background", CARD_BG)
        self.root.option_add("*Entry.Background", ENTRY_BG)

        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("Accent.TButton", font=("Segoe UI", 10, "bold"), padding=(12, 6), foreground="#ffffff", background=ACCENT_COLOR)
        style.map("Accent.TButton", background=[("active", "#1b5fd4"), ("pressed", "#154fae")])
        style.configure("Secondary.TButton", font=("Segoe UI", 10), padding=(10, 5))

        def create_card(master, title: str, *, expand: bool = False):
            wrapper = tk.Frame(master, bg=APP_BG)
            wrapper.pack(fill="both" if expand else "x", expand=expand, padx=12, pady=(0, 12))
            tk.Label(wrapper, text=title, font=("Segoe UI", 12, "bold"), fg=TEXT_COLOR, bg=APP_BG).pack(anchor="w", padx=4, pady=(0, 6))
            card = tk.Frame(wrapper, bg=CARD_BG, highlightbackground=BORDER_COLOR, highlightthickness=1, bd=0)
            card.pack(fill="both", expand=expand)
            return card

        def create_label(parent, **kwargs):
            options = {"bg": CARD_BG, "fg": TEXT_COLOR}
            options.update(kwargs)
            return tk.Label(parent, **options)

        def create_entry(parent, **kwargs):
            entry = tk.Entry(parent, **kwargs)
            entry.configure(bg=ENTRY_BG, relief="flat", highlightthickness=1, highlightbackground=BORDER_COLOR, highlightcolor=ACCENT_COLOR, insertbackground=TEXT_COLOR)
            return entry

        header_strip = tk.Frame(root, bg=ACCENT_COLOR)
        header_strip.pack(fill="x", pady=(0, 16))
        tk.Label(header_strip, text="Gerador de Provas - Moodle", font=("Segoe UI", 18, "bold"), fg="white", bg=ACCENT_COLOR).pack(pady=14)

        frm_header = create_card(root, "Cabeçalho da Prova")
        for col in (1, 3, 5):
            frm_header.columnconfigure(col, weight=1)

        create_label(frm_header, text="Instituição:", width=14, anchor="w").grid(row=0, column=0, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["instituicao"]).grid(row=0, column=1, columnspan=5, padx=(0, 8), pady=2, sticky="we")

        create_label(frm_header, text="Disciplina:", width=14, anchor="w").grid(row=1, column=0, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["disciplina"]).grid(row=1, column=1, padx=(0, 12), pady=2, sticky="we")
        create_label(frm_header, text="Etapa:", width=10, anchor="w").grid(row=1, column=2, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["etapa"], width=12).grid(row=1, column=3, padx=(0, 12), pady=2, sticky="we")
        create_label(frm_header, text="Peso:", width=10, anchor="w").grid(row=1, column=4, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["peso"], width=12).grid(row=1, column=5, padx=(0, 0), pady=2, sticky="we")

        create_label(frm_header, text="Curso:", width=14, anchor="w").grid(row=2, column=0, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["curso"]).grid(row=2, column=1, columnspan=3, padx=(0, 12), pady=2, sticky="we")
        create_label(frm_header, text="Pontos:", width=10, anchor="w").grid(row=2, column=4, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["pontos"], width=12).grid(row=2, column=5, padx=(0, 0), pady=2, sticky="we")

        create_label(frm_header, text="Professor:", width=14, anchor="w").grid(row=3, column=0, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["professor"]).grid(row=3, column=1, columnspan=3, padx=(0, 12), pady=2, sticky="we")
        create_label(frm_header, text="Data:", width=10, anchor="w").grid(row=3, column=4, padx=(0, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["data"], width=14).grid(row=3, column=5, padx=(0, 0), pady=2, sticky="we")

        ttk.Button(frm_header, text="Selecionar logo...", command=self._selecionar_logo, style="Secondary.TButton").grid(row=4, column=0, padx=(0, 4), pady=(6, 0), sticky="w")
        create_label(frm_header, textvariable=self.logo_name_var, anchor="w").grid(row=4, column=1, columnspan=2, padx=(0, 8), pady=(6, 0), sticky="we")
        ttk.Button(frm_header, text="Remover logo", command=self._remover_logo, style="Secondary.TButton").grid(row=4, column=3, padx=(0, 0), pady=(6, 0), sticky="e")
        create_label(frm_header, text="Nota:", width=10, anchor="w").grid(row=4, column=4, padx=(12, 4), pady=2, sticky="w")
        create_entry(frm_header, textvariable=self.header_vars["nota"], width=14).grid(row=4, column=5, padx=(0, 0), pady=2, sticky="we")

        frm_alunos = create_card(root, "Alunos")
        alunos_actions = tk.Frame(frm_alunos, bg=CARD_BG)
        alunos_actions.pack(fill="x", pady=(0, 8))
        ttk.Button(alunos_actions, text="Adicionar alunos...", command=self.add_alunos_dialog, style="Accent.TButton").pack(side="left", padx=(0, 8))
        ttk.Button(alunos_actions, text="Remover selecionado", command=self.remover_aluno_selecionado, style="Secondary.TButton").pack(side="left")

        alunos_list = tk.Frame(frm_alunos, bg=CARD_BG)
        alunos_list.pack(fill="x")
        self.alunos_list_var = tk.StringVar(value=self.alunos)
        self.alunos_listbox = tk.Listbox(alunos_list, listvariable=self.alunos_list_var, height=5, width=50, bd=0, selectmode="browse")
        self.alunos_listbox.configure(bg=ENTRY_BG, highlightthickness=1, highlightbackground=BORDER_COLOR, highlightcolor=ACCENT_COLOR, relief="flat", selectbackground="#dbe4ff")
        self.alunos_listbox.pack(side="left", fill="both", expand=True)
        sb_alunos = tk.Scrollbar(alunos_list, orient="vertical", command=self.alunos_listbox.yview)
        sb_alunos.pack(side="left", fill="y", padx=(6, 0))
        self.alunos_listbox.configure(yscrollcommand=sb_alunos.set)

        frm_xml = create_card(root, "Arquivos Moodle (XML)")
        ttk.Button(frm_xml, text="Adicionar XML(s)...", command=self.load_xmls, style="Accent.TButton").pack(anchor="w")

        frm_cat = create_card(root, "Categorias & Quantidades", expand=True)
        hdr = tk.Frame(frm_cat, bg=CARD_BG)
        hdr.pack(fill="x")
        create_label(hdr, text="Categoria", width=45, anchor="w", font=("Segoe UI", 10, "bold")).grid(row=0, column=0, padx=(0, 4), sticky="w")
        create_label(hdr, text="# Disponível", width=12, anchor="center", font=("Segoe UI", 10, "bold")).grid(row=0, column=1, padx=(0, 4))
        create_label(hdr, text="Qtd. desejada", width=12, anchor="center", font=("Segoe UI", 10, "bold")).grid(row=0, column=2, padx=(0, 4))

        self.scroll_tbl = ScrollableFrame(frm_cat, height=160, bg=CARD_BG)
        self.scroll_tbl.pack(fill="both", expand=True, pady=(6, 0))

        cat_actions = tk.Frame(frm_cat, bg=CARD_BG)
        cat_actions.pack(fill="x", pady=(6, 0))
        ttk.Button(
            cat_actions,
            text="Adicionar categoria...",
            command=self._adicionar_categoria_dialog,
            style="Secondary.TButton",
        ).pack(side="left", padx=(0, 6))

        actions = tk.Frame(root, bg=APP_BG)
        actions.pack(fill="x", pady=12)
        ttk.Button(actions, text="Gerar provas e gabarito", command=self.gerar_provas, style="Accent.TButton").pack(pady=4)

    def _selecionar_logo(self):
        path = filedialog.askopenfilename(
            title="Selecionar logo",
            filetypes=[
                ("Imagens", "*.png;*.jpg;*.jpeg;*.bmp;*.gif"),
                ("Todos os arquivos", "*.*"),
            ],
        )
        if not path:
            return
        try:
            with open(path, "rb") as fh:
                dados = fh.read()
        except OSError as exc:
            messagebox.showerror("Logo", f"NÃ£o foi possÃ­vel ler o arquivo selecionado.\n{exc}")
            return
        if not dados:
            messagebox.showwarning("Logo", "O arquivo escolhido estÃ¡ vazio.")
            return
        self.logo_path = path
        self.logo_data = dados
        self.logo_name_var.set(os.path.basename(path))

    def _remover_logo(self):
        self.logo_path = None
        self.logo_data = None
        if _load_default_logo_bytes():
            self.logo_name_var.set(f"{DEFAULT_LOGO_FILENAME} (padrão)")
        else:
            self.logo_name_var.set("(nenhum)")

    def _coletar_cabecalho(self) -> Dict[str, object]:
        info = {chave: var.get().strip() for chave, var in self.header_vars.items()}
        info = {k: v for k, v in info.items() if v}
        if self.logo_data:
            info["logo_bytes"] = bytes(self.logo_data)
            if self.logo_path:
                info["logo_filename"] = os.path.basename(self.logo_path)
        return info


    # ---------- MÃ©todos GUI ----------

    def add_alunos_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("Adicionar alunos")
        dlg.geometry("480x340")
        tk.Label(dlg, text="Informe um nome por linha (ou cole uma lista):").pack(pady=5)
        txt = tk.Text(dlg, height=12, width=56)
        txt.pack(padx=10)

        def confirmar():
            linhas = [ln.strip() for ln in txt.get("1.0", "end").splitlines()]
            novos = [l for l in linhas if l]
            if not novos:
                messagebox.showwarning("Aviso", "Nenhum aluno informado.")
                return
            self.alunos.extend(novos)
            self.alunos_list_var.set(self.alunos)
            dlg.destroy()
            messagebox.showinfo("Alunos", f"{len(novos)} aluno(s) adicionados. Total: {len(self.alunos)}")

        ttk.Button(dlg, text="Adicionar", command=confirmar, style="Accent.TButton").pack(pady=10)
        dlg.grab_set()
        dlg.wait_window()

    def remover_aluno_selecionado(self):
        sel = self.alunos_listbox.curselection()
        if not sel:
            messagebox.showwarning("Aviso", "Selecione um aluno para remover.")
            return
        idx = sel[0]
        nome = self.alunos[idx]
        if messagebox.askyesno("Confirmar", f"Remover '{nome}' da lista?"):
            del self.alunos[idx]
            self.alunos_list_var.set(self.alunos)

    def load_xmls(self):
        paths = filedialog.askopenfilenames(filetypes=[("Arquivos XML", "*.xml")])
        if not paths:
            return

        total_lidas = 0
        for path in paths:
            categoria_override = self._prompt_categoria_override(path)
            try:
                qs = carregar_questoes(path, categoria_override=categoria_override)
            except Exception as e:
                messagebox.showerror("Erro ao ler XML", f"{os.path.basename(path)}\n{e}")
                continue
            self.questoes.extend(qs)
            total_lidas += len(qs)

        if total_lidas == 0:
            messagebox.showwarning("Aviso", "Nenhuma questão 'calculatedmulti' ou 'multichoice' encontrada.")
            return

        self._reconstruir_tabela_categorias()
        messagebox.showinfo("XML", f"{total_lidas} questões carregadas.")

    def _prompt_categoria_override(self, path):
        dlg = tk.Toplevel(self.root)
        dlg.title("Categoria para o arquivo")
        dlg.geometry("620x180")
        tk.Label(dlg, text=f"Arquivo:\n{path}", wraplength=580, justify="left").pack(pady=5)
        tk.Label(dlg, text="(Opcional) Definir uma categoria única para todas as questões deste arquivo:").pack()
        ent = tk.Entry(dlg, width=74)
        ent.pack(pady=5)

        val = {"cat": None}
        def ok():
            txt = ent.get().strip()
            val["cat"] = txt if txt else None
            dlg.destroy()

        tk.Button(dlg, text="Continuar", command=ok).pack(pady=8)
        dlg.grab_set()
        dlg.wait_window()
        return val["cat"]

    def _reconstruir_tabela_categorias(self):
        valores_previos = {cat: entry.get() for cat, entry in self.plan_entries.items()}
        for child in self.scroll_tbl.inner.winfo_children():
            child.destroy()
        self.plan_entries.clear()

        counts: Dict[str, int] = defaultdict(int)
        for q in self.questoes:
            counts[q.categoria] += 1

        self.categorias_counts.clear()
        self.categorias_counts.update(counts)

        self.categorias_plan = [cat for cat in self.categorias_plan if counts.get(cat, 0) > 0]
        self.categorias_excluidas = {cat for cat in self.categorias_excluidas if counts.get(cat, 0) > 0}

        if not self.categorias_plan and counts:
            self.categorias_plan.extend(sorted(cat for cat, qtd in counts.items() if qtd > 0))
        else:
            for cat in sorted(counts):
                if counts[cat] <= 0:
                    continue
                if cat in self.categorias_plan or cat in self.categorias_excluidas:
                    continue
                self.categorias_plan.append(cat)

        for r, cat in enumerate(self.categorias_plan):
            disponivel = counts.get(cat, 0)
            tk.Label(self.scroll_tbl.inner, text=cat, width=45, anchor="w").grid(row=r, column=0, padx=2, pady=2, sticky="w")
            tk.Label(self.scroll_tbl.inner, text=str(disponivel), width=12, anchor="center").grid(row=r, column=1, padx=2, pady=2)

            ent = tk.Entry(self.scroll_tbl.inner, width=12, justify="center")
            valor_inicial = valores_previos.get(cat, "0") or "0"
            ent.insert(0, valor_inicial)
            if disponivel <= 0:
                ent.configure(state="disabled")
            ent.grid(row=r, column=2, padx=2, pady=2)
            self.plan_entries[cat] = ent

            btn_up = ttk.Button(
                self.scroll_tbl.inner,
                text="Subir",
                width=7,
                command=lambda c=cat: self._mover_categoria(c, -1),
                style="Secondary.TButton",
            )
            btn_up.grid(row=r, column=3, padx=2, pady=2)
            if r == 0:
                btn_up.configure(state="disabled")

            btn_down = ttk.Button(
                self.scroll_tbl.inner,
                text="Descer",
                width=7,
                command=lambda c=cat: self._mover_categoria(c, 1),
                style="Secondary.TButton",
            )
            btn_down.grid(row=r, column=4, padx=2, pady=2)
            if r == len(self.categorias_plan) - 1:
                btn_down.configure(state="disabled")

            btn_delete = ttk.Button(
                self.scroll_tbl.inner,
                text="Excluir",
                width=7,
                command=lambda c=cat: self._excluir_categoria(c),
                style="Secondary.TButton",
            )
            btn_delete.grid(row=r, column=5, padx=2, pady=2)

    def _mover_categoria(self, categoria: str, delta: int):
        if categoria not in self.categorias_plan:
            return
        indice_atual = self.categorias_plan.index(categoria)
        novo_indice = indice_atual + delta
        if novo_indice < 0 or novo_indice >= len(self.categorias_plan):
            return
        self.categorias_plan[indice_atual], self.categorias_plan[novo_indice] = (
            self.categorias_plan[novo_indice],
            self.categorias_plan[indice_atual],
        )
        self._reconstruir_tabela_categorias()

    def _excluir_categoria(self, categoria: str):
        if categoria not in self.categorias_plan:
            return
        if not messagebox.askyesno(
            "Excluir categoria",
            f"Deseja remover a categoria '{categoria}' do planejamento?",
            parent=self.root,
        ):
            return
        self.categorias_plan.remove(categoria)
        self.categorias_excluidas.add(categoria)
        self._reconstruir_tabela_categorias()

    def _adicionar_categoria_dialog(self):
        counts: Dict[str, int] = defaultdict(int)
        for questao in self.questoes:
            counts[questao.categoria] += 1
        disponiveis = sorted(
            cat
            for cat, qtd in counts.items()
            if qtd > 0 and cat not in self.categorias_plan
        )
        if not disponiveis:
            messagebox.showinfo(
                "Categorias",
                "Não há categorias disponíveis para adicionar.",
                parent=self.root,
            )
            return

        dlg = tk.Toplevel(self.root)
        dlg.title("Adicionar categoria")
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.configure(bg=CARD_BG)

        tk.Label(
            dlg,
            text="Selecione a categoria que deseja adicionar:",
            bg=CARD_BG,
            fg=TEXT_COLOR,
            wraplength=320,
            justify="left",
        ).pack(padx=12, pady=(12, 6), anchor="w")

        list_var = tk.StringVar(value=disponiveis)
        listbox = tk.Listbox(
            dlg,
            listvariable=list_var,
            height=min(len(disponiveis), 10),
            width=46,
            selectmode="browse",
        )
        listbox.pack(padx=12, pady=(0, 12), fill="both", expand=True)
        if disponiveis:
            listbox.selection_set(0)

        buttons = tk.Frame(dlg, bg=CARD_BG)
        buttons.pack(fill="x", padx=12, pady=(0, 12))

        def confirmar():
            selecao = listbox.curselection()
            if not selecao:
                messagebox.showwarning(
                    "Adicionar categoria",
                    "Selecione uma categoria antes de continuar.",
                    parent=dlg,
                )
                return
            categoria = disponiveis[selecao[0]]
            if categoria not in self.categorias_plan:
                self.categorias_plan.append(categoria)
            if categoria in self.categorias_excluidas:
                self.categorias_excluidas.remove(categoria)
            dlg.destroy()
            self._reconstruir_tabela_categorias()

        def cancelar():
            dlg.destroy()

        ttk.Button(
            buttons,
            text="Cancelar",
            command=cancelar,
            style="Secondary.TButton",
            width=12,
        ).pack(side="right", padx=(6, 0))
        ttk.Button(
            buttons,
            text="Adicionar",
            command=confirmar,
            style="Accent.TButton",
            width=12,
        ).pack(side="right")

        dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", cancelar)
        dlg.wait_window()

    def _selecionar_questoes_por_plano(self):
        plano: List[Tuple[str, int]] = []
        for cat in self.categorias_plan:
            entry = self.plan_entries.get(cat)
            if entry is None:
                continue
            try:
                qtd = int(entry.get())
                if qtd < 0:
                    qtd = 0
            except ValueError:
                qtd = 0

            disponiveis = [q for q in self.questoes if q.categoria == cat]
            limite = len(disponiveis)
            if qtd > limite:
                if limite == 0 and qtd > 0:
                    messagebox.showwarning(
                        'Aviso',
                        f"Categoria '{cat}' não possui questões disponíveis.",
                    )
                elif limite > 0:
                    messagebox.showwarning(
                        'Aviso',
                        f"Categoria '{cat}' solicitou {qtd}, mas só há {limite} disponíveis. Ajustando para {limite}.",
                    )
                qtd = limite
                entry.delete(0, tk.END)
                entry.insert(0, str(qtd))
            plano.append((cat, qtd))

        selecionadas: List[Question] = []
        problematicas: List[Tuple[str, Question]] = []

        for cat, qtd in plano:
            if qtd <= 0:
                continue

            disponiveis = [q for q in self.questoes if q.categoria == cat and q not in selecionadas]
            if not disponiveis:
                continue

            random.shuffle(disponiveis)
            validas: List[Question] = []
            fallback: List[Question] = []
            vistos = set()

            for questao in disponiveis:
                if questao in vistos:
                    continue
                vistos.add(questao)
                if questao.has_missing_images():
                    fallback.append(questao)
                    problematicas.append((cat, questao))
                else:
                    validas.append(questao)
                if len(validas) == qtd:
                    break

            if len(validas) < qtd and fallback:
                faltantes = min(qtd - len(validas), len(fallback))
                validas.extend(fallback[:faltantes])

            selecionadas.extend(validas[:qtd])

        return selecionadas, problematicas

    def _sanitizar_nome(self, nome: str) -> str:
        nome = nome.strip()
        nome = re.sub(r"[\\/:*?\"<>|]+", "_", nome)  # invÃ¡lidos em arquivo (Windows)
        nome = re.sub(r"\s+", "_", nome)
        return nome or "aluno"

    def gerar_provas(self):
        if not self.alunos:
            messagebox.showwarning('Aviso', 'Adicione alunos antes de gerar.')
            return
        if not self.questoes:
            messagebox.showwarning('Aviso', 'Carregue pelo menos um XML antes de gerar.')
            return

        timestamp = datetime.now().strftime("%Y-%m-%d-%H.%M.%S")
        base_dir = Path(__file__).resolve().parent
        output_dir = base_dir / f"outputl{timestamp}"
        try:
            output_dir.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            messagebox.showerror("Erro ao criar pasta", f"Não foi possível criar a pasta de saída.\n{exc}")
            return

        header_info = self._coletar_cabecalho()
        exames: List[Exam] = []
        problemas_por_categoria: Dict[str, Set[str]] = defaultdict(set)
        usados_sem_imagem: Set[Tuple[str, str]] = set()

        for aluno in self.alunos:
            selecionadas, problematicas = self._selecionar_questoes_por_plano()
            if not selecionadas:
                messagebox.showwarning('Aviso', 'Plano de categorias vazio (todas quantidades = 0).')
                return

            for cat, questao in problematicas:
                problemas_por_categoria[cat].add(questao.nome)

            instancias: List[Dict] = []
            for questao in selecionadas:
                instancias.append(questao.instantiate())
                if questao.has_missing_images():
                    usados_sem_imagem.add((questao.categoria, questao.nome))
                    problemas_por_categoria[questao.categoria].add(questao.nome)

            prova = Exam(aluno, instancias, header_info=dict(header_info))
            nome_arquivo = f"prova_{self._sanitizar_nome(aluno)}.pdf"
            prova.export_pdf(str(output_dir / nome_arquivo))
            exames.append(prova)

        pdf_unico_path = output_dir / 'todas_as_provas.pdf'
        gabarito_path = output_dir / 'gabarito_consolidado.pdf'

        self._exportar_pdf_unico(exames, pdf_unico_path)
        exportar_gabarito_pdf(exames, gabarito_path)

        if problemas_por_categoria:
            linhas = []
            for categoria in sorted(problemas_por_categoria):
                nomes = ", ".join(sorted(problemas_por_categoria[categoria]))
                linhas.append(f"{categoria}: {nomes}")
            mensagem = "As seguintes questões possuem imagens indisponíveis e foram re-sorteadas quando possível:\n- " + "\n- ".join(linhas)
            if usados_sem_imagem:
                restantes = ", ".join(sorted({f"{cat} - {nome}" for cat, nome in usados_sem_imagem}))
                mensagem += "\n\nSem alternativas disponíveis para: " + restantes
            messagebox.showwarning("Questões com imagens ausentes", mensagem)

        messagebox.showinfo(
            "Sucesso",
            "Provas individuais, PDF único e gabarito gerados com sucesso!\n"
            f"Arquivos salvos em:\n{output_dir}",
        )

    def _exportar_pdf_unico(self, exames, path):
        path = str(path)
        doc = SimpleDocTemplate(
            path,
            pagesize=A4,
            leftMargin=2 * cm,
            rightMargin=2 * cm,
            topMargin=2 * cm,
            bottomMargin=2 * cm,
        )
        flow: List[Flowable] = []
        for idx, exam in enumerate(exames):
            if idx > 0:
                flow.append(StudentNameSetter(exam.aluno))
                flow.append(StudentPageBreak(exam.aluno))
            flow.extend(exam._story())
        if not flow:
            doc.build([])
            return
        if exames:
            doc._pending_student_name = exames[0].aluno
            doc._current_student_name = exames[0].aluno
        doc.build(
            flow,
            onFirstPage=_draw_student_name_header,
            onLaterPages=_draw_student_name_header,
        )


# --------- MAIN ---------
if __name__ == "__main__":
    root = tk.Tk()
    app = App(root)
    root.mainloop()
