import os
import re
import math
import random
import ast
import operator
import tkinter as tk
from tkinter import filedialog, messagebox
import xml.etree.ElementTree as ET
from collections import defaultdict

# ReportLab (apenas texto/tabelas; seu código não usa imagens)
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle
from reportlab.lib.styles import getSampleStyleSheet
from reportlab.lib import colors

# =====================================================
# Avaliação segura de expressões {= ... } (compatível Moodle)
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

def _eval_ast(node):
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (int, float)):
            return node.value
        raise ValueError("Constante não numérica.")
    if isinstance(node, ast.Num):  # compat <3.8
        return node.n
    if isinstance(node, ast.BinOp):
        left = _eval_ast(node.left)
        right = _eval_ast(node.right)
        op = _ALLOWED_OPS.get(type(node.op))
        if op is None:
            raise ValueError("Operador não permitido.")
        return op(left, right)
    if isinstance(node, ast.UnaryOp):
        op = _ALLOWED_OPS.get(type(node.op))
        if op is None:
            raise ValueError("Operador unário não permitido.")
        return op(_eval_ast(node.operand))
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name) and node.func.id in _ALLOWED_FUNCS:
            fn = _ALLOWED_FUNCS[node.func.id]
            args = [_eval_ast(a) for a in node.args]
            if any(not isinstance(a, (int, float)) for a in args):
                raise ValueError("Argumento inválido.")
            return fn(*args)
        raise ValueError("Função não permitida.")
    if isinstance(node, ast.Name):
        if node.id in _ALLOWED_CONSTS:
            return _ALLOWED_CONSTS[node.id]
        raise ValueError("Nome não permitido.")
    # nada de atributos, subscripts, etc.
    raise ValueError("Operação não permitida.")

def _preprocess_expr(expr: str) -> str:
    """
    Normaliza expressões estilo Moodle:
    - '^' -> '**'
    - 'ln(' -> 'log('
    - remove espaços
    """
    s = expr.strip()
    s = s.replace("^", "**")
    s = s.replace("ln(", "log(")
    s = re.sub(r"\s+", "", s)
    return s

def avaliar_expressao(expr: str) -> float:
    # a chamada externa já converte vírgula -> ponto; aqui só normalizamos Moodle->Python
    expr_norm = _preprocess_expr(expr)
    tree = ast.parse(expr_norm, mode="eval")
    return _eval_ast(tree.body)

def formatar_numero_pt2(x: float) -> str:
    """Formata como 1.000,00 (milhar ponto, decimal vírgula)."""
    return f"{x:,.2f}".replace(",", "_").replace(".", ",").replace("_", ".")

# =====================================================
# Utilidades
# =====================================================

def letters_for(n: int):
    """Gera letras a, b, c, ... até n itens (suporta > 26 com aa, ab, ...)."""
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

def add_blank_answer_tables(flow, num_q, title="Gabarito (preencha)"):
    """
    Adiciona ao flow tabelas de gabarito em blocos de até 15 questões por linha.
    Cada bloco tem header Qx e uma linha vazia para o aluno marcar a alternativa.
    """
    styles = getSampleStyleSheet()
    flow.append(Paragraph(title, styles["Heading2"]))
    # quebra em blocos de 15 para caber bem
    block = 15
    start = 1
    while start <= num_q:
        end = min(start + block - 1, num_q)
        headers = [f"Q{i}" for i in range(start, end + 1)]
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
    flow.append(Spacer(1, 12))

# =====================================================
# Classes de domínio
# =====================================================

class Dataset:
    def __init__(self, name, values):
        self.name = name
        self.values = values
    def sample(self):
        return random.choice(self.values)

class Question:
    """
    Representa tanto calculatedmulti quanto multichoice.
    Para multichoice, datasets será {} (vazio).
    """
    def __init__(self, categoria, nome, enunciado, respostas, datasets, corretas):
        self.categoria = categoria
        self.nome = nome
        self.enunciado = enunciado
        self.respostas = respostas          # lista de strings (podem conter {=...} e {var})
        self.datasets = datasets            # dict nome->Dataset (vazio para multichoice)
        self.corretas = corretas            # índices das corretas (todas com fraction > 0)

    def instantiate(self):
        # escolhe 1 valor para cada dataset (coringa)
        valores = {k: ds.sample() for k, ds in self.datasets.items()}
        enunciado = self._processar_texto(self.enunciado, valores)
        alternativas = [self._processar_texto(r, valores) for r in self.respostas]

        # guarda texto das alternativas corretas ANTES de embaralhar
        corretas_texto = [alternativas[i] for i in self.corretas if i < len(alternativas)]

        # embaralha as alternativas
        alternativas_emb = alternativas[:]
        random.shuffle(alternativas_emb)

        # mapeia corretas para os novos índices
        corretas_emb = [i for i, alt in enumerate(alternativas_emb) if alt in corretas_texto]

        return {
            "nome": self.nome,
            "enunciado": enunciado,
            "alternativas": alternativas_emb,
            "corretas": corretas_emb
        }

    def _processar_texto(self, texto, valores):
        texto = texto or ""
        # Remove HTML simples
        texto = re.sub(r"<.*?>", "", texto, flags=re.DOTALL)

        # Remove \( e \) (marcadores LaTeX inline)
        texto = texto.replace(r"\(", "").replace(r"\)", "")

        # Substitui \Omega por Ω
        texto = texto.replace(r"\Omega", "Ω")

        # Substitui {var} por valor do dataset (se houver)
        for k, v in valores.items():
            texto = texto.replace(f"{{{k}}}", str(v))

        # Avalia {= ... } e formata como 1.000,00
        def _repl(m):
            expr = m.group(1).replace(",", ".")  # aceita vírgula decimal na expressão
            val = avaliar_expressao(expr)
            return formatar_numero_pt2(val)

        texto = re.sub(r"\{=([^{}]+)\}", _repl, texto)

        return texto.strip()

class Exam:
    def __init__(self, aluno, questoes):
        self.aluno = aluno
        self.questoes = questoes

    def export_pdf(self, path):
        doc = SimpleDocTemplate(path)
        styles = getSampleStyleSheet()
        flow = [Paragraph(f"Prova de {self.aluno}", styles["Heading1"]), Spacer(1, 10)]

        # Tabela de gabarito em branco no início
        add_blank_answer_tables(flow, len(self.questoes))

        flow.append(Spacer(1, 10))
        for i, q in enumerate(self.questoes, 1):
            flow.append(Paragraph(f"Questão {i}: {q['enunciado']}", styles["Normal"]))
            letters = letters_for(len(q["alternativas"]))
            for letra, alt in zip(letters, q["alternativas"]):
                flow.append(Paragraph(f"({letra}) {alt}", styles["Normal"]))
            flow.append(Spacer(1, 12))
        doc.build(flow)

# =====================================================
# Parsing do XML de export do Moodle (calculatedmulti + multichoice)
# =====================================================

def _parse_correct_indices(respostas_nodes):
    """
    Recebe <answer ... fraction="..."> e retorna os índices com fração > 0.
    Em calculatedmulti geralmente só a correta tem 100.
    Em multichoice pode haver múltiplas corretas (frações positivas).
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

        # categoria do arquivo (ou a real do XML)
        cat = categoria_override or (
            q.find("category").find("text").text if q.find("category") is not None else "Sem categoria"
        )
        nome = q.find("name").find("text").text if q.find("name") is not None else "Sem título"
        enunciado = q.find("questiontext").find("text").text if q.find("questiontext") is not None else ""

        respostas_nodes = q.findall("answer")
        respostas = [r.find("text").text if r.find("text") is not None else "" for r in respostas_nodes]
        corretas = _parse_correct_indices(respostas_nodes)

        datasets = {}
        if qtype == "calculatedmulti":
            ds_defs = q.find("dataset_definitions")
            if ds_defs is not None:
                for d in ds_defs.findall("dataset_definition"):
                    ds_name = d.find("name").find("text").text
                    valores = [float(it.find("value").text) for it in d.find("dataset_items").findall("dataset_item")]
                    datasets[ds_name] = Dataset(ds_name, valores)

        # Para multichoice, datasets permanece vazio (sem coringas)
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

class ScrollableFrame(tk.Frame):
    def __init__(self, master, height=200, *args, **kwargs):
        super().__init__(master, *args, **kwargs)
        canvas = tk.Canvas(self, height=height)
        vsb = tk.Scrollbar(self, orient="vertical", command=canvas.yview)
        self.inner = tk.Frame(canvas)
        self.inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=self.inner, anchor="nw")
        canvas.configure(yscrollcommand=vsb.set)
        canvas.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")

class App:
    def __init__(self, root):
        self.root = root
        self.root.title("Gerador de Provas Moodle")
        self.root.geometry("780x580")

        self.alunos = []
        self.questoes = []
        self.plan_entries = {}  # cat -> Entry
        self.categorias_counts = defaultdict(int)

        tk.Label(root, text="⚡ Gerador de Provas - Moodle", font=("Arial", 16, "bold")).pack(pady=10)

        # --- Alunos ---
        frm_alunos = tk.LabelFrame(root, text="Alunos", padx=10, pady=10)
        frm_alunos.pack(fill="x", padx=10, pady=5)
        tk.Button(frm_alunos, text="Adicionar alunos…", command=self.add_alunos_dialog, width=20).pack(side="left", padx=5)
        tk.Button(frm_alunos, text="Remover selecionado", command=self.remover_aluno_selecionado, width=20).pack(side="left", padx=5)

        self.alunos_list_var = tk.StringVar(value=self.alunos)
        self.alunos_listbox = tk.Listbox(frm_alunos, listvariable=self.alunos_list_var, height=4, width=50)
        self.alunos_listbox.pack(side="left", padx=10)
        sb_alunos = tk.Scrollbar(frm_alunos, orient="vertical", command=self.alunos_listbox.yview)
        sb_alunos.pack(side="left", fill="y")
        self.alunos_listbox.configure(yscrollcommand=sb_alunos.set)

        # --- XML ---
        frm_xml = tk.LabelFrame(root, text="Arquivos Moodle (XML)", padx=10, pady=10)
        frm_xml.pack(fill="x", padx=10, pady=5)
        tk.Button(frm_xml, text="Adicionar XML(s)…", command=self.load_xmls, width=20).pack(side="left")

        # --- Categorias/Plano ---
        frm_cat = tk.LabelFrame(root, text="Categorias & Quantidades", padx=10, pady=10)
        frm_cat.pack(fill="both", expand=True, padx=10, pady=5)

        hdr = tk.Frame(frm_cat)
        hdr.pack(fill="x")
        tk.Label(hdr, text="Categoria", width=45, anchor="w", font=("Arial", 10, "bold")).grid(row=0, column=0)
        tk.Label(hdr, text="# Disponível", width=12, anchor="center", font=("Arial", 10, "bold")).grid(row=0, column=1)
        tk.Label(hdr, text="Qtd. desejada", width=12, anchor="center", font=("Arial", 10, "bold")).grid(row=0, column=2)

        # altura reduzida (220) para garantir o botão visível
        self.scroll_tbl = ScrollableFrame(frm_cat, height=220)
        self.scroll_tbl.pack(fill="both", expand=True, pady=5)

        # --- Gerar provas ---
        tk.Button(root, text="📝 Gerar provas e gabarito", command=self.gerar_provas, height=2).pack(pady=10)

    # ---------- Métodos GUI ----------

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

        tk.Button(dlg, text="Adicionar", command=confirmar).pack(pady=10)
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
        messagebox.showinfo("XML", f"{total_lidas} questão(ões) carregadas.")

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
        for child in self.scroll_tbl.inner.winfo_children():
            child.destroy()
        self.plan_entries.clear()
        self.categorias_counts.clear()

        for q in self.questoes:
            self.categorias_counts[q.categoria] += 1

        for r, (cat, disponivel) in enumerate(sorted(self.categorias_counts.items()), start=0):
            tk.Label(self.scroll_tbl.inner, text=cat, width=45, anchor="w").grid(row=r, column=0, padx=2, pady=2, sticky="w")
            tk.Label(self.scroll_tbl.inner, text=str(disponivel), width=12, anchor="center").grid(row=r, column=1, padx=2, pady=2)
            ent = tk.Entry(self.scroll_tbl.inner, width=12, justify="center")
            ent.insert(0, "0")
            ent.grid(row=r, column=2, padx=2, pady=2)
            self.plan_entries[cat] = ent

    def _selecionar_questoes_por_plano(self):
        plano = {}
        for cat, entry in self.plan_entries.items():
            try:
                qtd = int(entry.get())
                if qtd < 0:
                    qtd = 0
            except ValueError:
                qtd = 0
            plano[cat] = qtd

        selecionadas = []
        for cat, qtd in plano.items():
            if qtd <= 0:
                continue
            disponiveis = [q for q in self.questoes if q.categoria == cat]
            if len(disponiveis) < qtd:
                messagebox.showwarning(
                    "Aviso",
                    f"Categoria '{cat}' solicitou {qtd}, mas só há {len(disponiveis)} disponíveis. Usando todas."
                )
            escolhidas = random.sample(disponiveis, min(qtd, len(disponiveis)))
            selecionadas.extend(escolhidas)
        return selecionadas

    def _sanitizar_nome(self, nome: str) -> str:
        nome = nome.strip()
        nome = re.sub(r"[\\/:*?\"<>|]+", "_", nome)  # inválidos em arquivo (Windows)
        nome = re.sub(r"\s+", "_", nome)
        return nome or "aluno"

    def gerar_provas(self):
        if not self.alunos:
            messagebox.showwarning("Aviso", "Adicione alunos antes de gerar.")
            return
        if not self.questoes:
            messagebox.showwarning("Aviso", "Carregue pelo menos um XML antes de gerar.")
            return

        exames = []
        for aluno in self.alunos:
            sorteadas = self._selecionar_questoes_por_plano()
            if not sorteadas:
                messagebox.showwarning("Aviso", "Plano de categorias vazio (todas quantidades = 0).")
                return
            inst = [q.instantiate() for q in sorteadas]
            prova = Exam(aluno, inst)
            # PDF individual
            nome_arquivo = f"prova_{self._sanitizar_nome(aluno)}.pdf"
            prova.export_pdf(nome_arquivo)
            exames.append(prova)

        # PDF único com todas as provas
        self._exportar_pdf_unico(exames, "todas_as_provas.pdf")

        # Gabarito
        exportar_gabarito_pdf(exames, "gabarito_consolidado.pdf")

        messagebox.showinfo("Sucesso", "✅ Provas individuais, PDF único e gabarito gerados com sucesso!")

    def _exportar_pdf_unico(self, exames, path):
        doc = SimpleDocTemplate(path)
        styles = getSampleStyleSheet()
        flow = []
        for idx, exam in enumerate(exames):
            flow.append(Paragraph(f"Prova de {exam.aluno}", styles["Heading1"]))
            flow.append(Spacer(1, 10))

            # Tabela de gabarito em branco no início de cada prova do PDF único
            add_blank_answer_tables(flow, len(exam.questoes))

            flow.append(Spacer(1, 10))
            for i, q in enumerate(exam.questoes, 1):
                flow.append(Paragraph(f"Questão {i}: {q['enunciado']}", styles["Normal"]))
                letters = letters_for(len(q["alternativas"]))
                for letra, alt in zip(letters, q["alternativas"]):
                    flow.append(Paragraph(f"({letra}) {alt}", styles["Normal"]))
                flow.append(Spacer(1, 12))
            if idx < len(exames) - 1:
                flow.append(PageBreak())
        doc.build(flow)

# --------- MAIN ---------
if __name__ == "__main__":
    root = tk.Tk()
    app = App(root)
    root.mainloop()
