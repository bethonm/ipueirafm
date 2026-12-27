#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Editar_App.pyw — Editor visual do aplicativo da rádio (PWA).

Fica na RAIZ do projeto. Dê dois cliques (precisa do Python 3):
abre a janela de edição e o app no navegador, em tempo real.
Edite nome, slogan, cidade, site, streaming, WhatsApp, redes,
cores, slides, logo, volume, autoplay, relógio/temperatura e
TODOS os textos e tamanhos da tela (aba Tela/Textos)
SEM gravar nada de vez ao editar: editar só muda a memória
do editor. A prévia no navegador NÃO atualiza sozinha por
padrão — clique em "Atualizar prévia" quando quiser ver, ou
ligue "Atualizar prévia ao editar" para voltar ao tempo real.
Prévia NÃO é salvamento: nenhum arquivo muda ao editar.

  SÓ APLICAR        grava na pasta do projeto (config.js com
                    backup datado, manifest/título, cache),
                    SEM gerar zip nenhum.
  APLICAR e gerar zip  grava igual e ainda gera o zip pronto
                    para publicar (sem o editor).
  DESCARTAR volta tudo ao que está gravado no projeto.

O editor NÃO salva automaticamente: editar e atualizar a
prévia não gravam nada. Só APLICAR grava. Quem quiser pode ligar
"Salvar automaticamente após inatividade" (vem DESLIGADO,
com segundos configuráveis; a contagem começa ao ligar e
pausa com diálogo aberto); fechando com alterações não
aplicadas, o editor pergunta Aplicar/Descartar/Cancelar.

Se o config.js estiver fora do formato que o editor entende
com segurança (ele entende texto concatenado com + e conta
numérica simples), o editor avisa e NÃO abre/aplica/salva
sozinho até o arquivo ser corrigido — nada é lido pela metade.
Campo conhecido com tipo errado (ex.: autoplay: "false",
volumeInicial: "80", slides: {}) também recusa: tipo errado
nunca vira padrão nem é apagado em silêncio. Campo AUSENTE,
esse sim, continua valendo o padrão.

Só biblioteca padrão do Python. A prévia roda em servidor local
(127.0.0.1); o script de recarregamento automático só existe na
resposta desse servidor — nunca é gravado no index.html.
"""
import html
import json
import math
import os
import hmac
import re
import secrets
import tempfile
import unicodedata
import zlib
import shutil
import struct
import sys
import threading
import time
import webbrowser
import zipfile
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse

ROOT = Path(__file__).resolve().parent
CONFIG_PATH = ROOT / "config.js"

# Tetos de imagem (declarados): conferidos ANTES de decodificar,
# pelas dimensões declaradas no cabeçalho — logo gigante de
# arquivo pequeno (bomba de descompressão) é recusada sem abrir.
PESO_MAX_IMAGEM = 2 * 1024 * 1024
LOGO_MAX_LADO = 3000
LOGO_MAX_PIXELS = 6_000_000
SLIDE_MAX_LADO = 6000
SLIDE_MAX_PIXELS = 24_000_000
EXTENSOES_IMAGEM = {"png": (".png",), "jpeg": (".jpg", ".jpeg"),
                    "webp": (".webp",)}

def resumo_digitado(valor):
    """Mostra o digitado sem despejar milhares de dígitos nem
    levantar no limite de conversão int->str do Python."""
    if isinstance(valor, bool) or valor is None:
        return repr(valor)
    if isinstance(valor, int):
        try:
            texto = str(valor)
        except ValueError:
            return "inteiro gigante (%d bits)" % valor.bit_length()
    elif isinstance(valor, float):
        texto = repr(valor)
    else:
        texto = str(valor)
    if len(texto) <= 60:
        return repr(texto) if isinstance(valor, str) else texto
    resumo = texto[:24] + "…" + texto[-8:]
    if isinstance(valor, str):
        resumo = repr(resumo)
    return "%s (%d caracteres)" % (resumo, len(texto))

def _decodificar_texto(bruto, rotulo="config.js"):
    """(texto, era_cp1252): UTF-8 (com ou sem BOM) ou cp1252.

    Byte inválido nos dois = erro claro, sem gravar nada."""
    try:
        return bruto.decode("utf-8-sig"), False
    except UnicodeDecodeError:
        pass
    try:
        return bruto.decode("cp1252"), True
    except UnicodeDecodeError:
        raise ValueError(
            "%s não é UTF-8 nem cp1252 (byte inválido). Corrija a "
            "codificação do arquivo; nada foi gravado." % rotulo)

def _ler_config_arquivo(caminho):
    """Helper único de leitura do config.js (GUI/aplicar/descartar)."""
    return _decodificar_texto(
        _ler_bytes_limitado(caminho, 4 * 1024 * 1024, "config.js"),
        "config.js")

def _ler_bytes_limitado(caminho, teto, rotulo):
    """Lê no máximo teto bytes: stat antes + leitura limitada.

    Nunca read_bytes() inteiro de arquivo gigante."""
    caminho = Path(caminho)
    tamanho = caminho.stat().st_size
    if tamanho > teto:
        raise ValueError(
            "%s pesa %.1f MB (máximo %.0f MB): reduza o arquivo "
            "antes de usar no app."
            % (rotulo, tamanho / 1048576, teto / 1048576))
    with open(caminho, "rb") as f:
        dados = f.read(teto + 1)
    if len(dados) > teto:
        raise ValueError("%s passou do teto de tamanho." % rotulo)
    return dados

def _ler_imagem_arquivo(caminho, rotulo):
    return _ler_bytes_limitado(caminho, PESO_MAX_IMAGEM, rotulo)

def _componente_symlink(raiz, rel):
    """Primeiro componente symlink de raiz/rel, ou None."""
    atual = Path(raiz)
    for parte in Path(rel).parts:
        atual = atual / parte
        if atual.is_symlink():
            return atual
    return None

CAMPOS_TEXTO = ["nome", "slogan", "cidade", "logo", "streamUrl",
                "musicaAtualUrl", "whatsapp", "site", "instagram",
                "facebook", "youtube", "tiktok", "posicaoSlides"]
CORES = ["fundo", "fundo2", "destaque", "destaque2", "texto", "textoSuave",
         "cartao"]
ROTULOS_COR = {"fundo": "Fundo (baixo)", "fundo2": "Fundo (cima)",
               "destaque": "Destaque (play/títulos)",
               "destaque2": "Destaque 2 (degradê)",
               "texto": "Texto principal", "textoSuave": "Texto secundário",
               "cartao": "Retângulo do app"}

# Textos visíveis da tela: (chave, rótulo no editor, padrão, teto)
TEXTOS_TELA = [
    ("tocandoAgora", "Rótulo da música", "Tocando agora", 120),
    ("statusParado", "Status parado", "Toque em ▶ para ouvir", 120),
    ("statusTocando", "Status tocando ({nome})", "Você está ouvindo {nome} ao vivo.", 120),
    ("statusConectando", "Status conectando", "Conectando à rádio…", 120),
    ("statusReconectando", "Status reconectando", "Reconectando…", 120),
    ("statusCarregando", "Status carregando", "Carregando o áudio…", 120),
    ("statusPausado", "Status pausado", "Pausado. Toque em ▶ para ouvir de novo.", 120),
    ("statusErroConexao", "Status erro de conexão", "Não consegui conectar ao stream. Confira se a rádio está no ar e toque para tentar de novo.", 300),
    ("statusDesligado", "Status desligado pelo timer", "Desligado pelo temporizador. Toque em ▶ para ouvir de novo.", 120),
    ("statusVaiDesligar", "Status vai desligar ({minutos})", "A rádio vai desligar sozinha em {minutos} minutos.", 120),
    ("statusInstalado", "Status após instalar", "Aplicativo instalado. Bom som!", 120),
    ("botaoInstalar", "Botão instalar", "📲 Instalar o app", 120),
    ("botaoInstalado", "Botão já instalado", "✅ Aplicativo instalado", 120),
    ("botaoCompartilhar", "Botão compartilhar", "💬 Compartilhar no WhatsApp", 120),
    ("botaoCopiar", "Botão copiar link", "Copiar link", 120),
    ("botaoPedirMusica", "Botão pedir música", "Pedir música no WhatsApp", 120),
    ("pausarSlides", "Botão pausar slides", "Pausar slides", 120),
    ("retomarSlides", "Botão retomar slides", "Retomar slides", 120),
    ("desligarNao", "Desligar: opção não", "Desligar: não", 120),
    ("desligar15", "Desligar: opção 15 min", "Desligar: 15 min", 120),
    ("desligar30", "Desligar: opção 30 min", "Desligar: 30 min", 120),
    ("desligar60", "Desligar: opção 1 hora", "Desligar: 1 hora", 120),
    ("instalarArquivo", "Instalar: abrindo arquivo", "Para instalar, primeiro publique a página no GitHub Pages e abra o endereço https:// no celular. Abrindo o arquivo solto, o navegador não instala.", 300),
    ("instalarIos", "Instalar: iPhone/iPad", "No iPhone/iPad: toque em Compartilhar no navegador e depois em “Adicionar à Tela de Início”.", 300),
    ("instalarAndroid", "Instalar: Android", "No Android: abra o menu ⋮ do Chrome e toque em “Instalar app” ou “Adicionar à tela inicial”. Se a opção não aparecer, feche e abra o link de novo depois de alguns segundos.", 300),
    ("instalarComputador", "Instalar: computador", "No computador: clique no ícone de instalar na barra de endereço do Chrome/Edge, ou abra o menu do navegador e procure “Instalar aplicativo”.", 300),
    ("jaInstalado", "Mensagem já instalado", "O aplicativo já está instalado neste aparelho.", 120),
    ("linkCopiado", "Mensagem link copiado", "Link copiado. É só colar onde quiser compartilhar.", 120),
    ("compartilharTexto", "Texto ao compartilhar ({nome}/{slogan})", "Ouça {nome} ao vivo: {slogan}", 120),
    ("erroStreamSemLink", "Erro: stream sem link", "Falta configurar o link do stream no arquivo config.js.", 300),
    ("erroStreamInvalido", "Erro: stream inválido", "O link do stream no config.js não é um endereço válido.", 300),
    ("erroStreamSenha", "Erro: stream com senha", "O link do stream não pode conter senha. Cole só o endereço de escuta.", 300),
    ("erroStreamProtocolo", "Erro: stream sem https", "O link do stream precisa começar com https://.", 300),
    ("erroStreamHttp", "Erro: stream http bloqueado", "O stream está em http:// e o navegador bloqueia. É preciso um link https://.", 300),
    ("statusSinalInstavel", "Status sinal instável", "Sinal instável, aguardando o áudio…", 120),
    ("statusTransmissaoEncerrou", "Status transmissão encerrou", "A transmissão encerrou a conexão.", 120),
    ("statusNaoConectou", "Status não conectou", "Não consegui conectar.", 120),
    ("statusAudioTravou", "Status áudio travou", "O áudio travou. Reconectando…", 120),
    ("statusSinalTravou", "Status sinal travou", "O sinal travou. Reconectando…", 120),
    ("statusNovaTentativa", "Status nova tentativa ({segundos})", "Nova tentativa em {segundos}s…", 120),
    ("copiarReserva", "Copiar link: reserva ({link})", "Copie o endereço da barra do navegador: {link}", 300),
    ("copiarSemLink", "Copiar link: sem link ainda", "Publique a página no GitHub Pages para ter um link para compartilhar.", 300),
    ("pedirMusicaTexto", "Mensagem pedir música ({nome})", "Olá, {nome}! Quero pedir uma música:", 300),
    ("slideImagemQuebradaTitulo", "Slide: imagem quebrada (título)", "Imagem do comercial não carregou", 120),
    ("slideImagemQuebradaTexto", "Slide: imagem quebrada ({imagem})", "Confira o nome do arquivo no config.js: {imagem}", 300),
    ("slideImagemQuebradaCurta", "Slide: imagem quebrada (curta)", "Imagem do comercial não carregou: confira o nome no config.js.", 300),
    ("toqueParaOuvir", "Aviso grande do autoplay", "▶ Toque para ouvir", 120)
]
# Tamanhos da tela: (chave, rótulo, padrão, mínimo, máximo)
TAMANHOS_TELA = [
    ("hora", "Hora certa (px)", 30, 18, 44),
    ("dataTemp", "Data e temperatura (px)", 14, 10, 20),
    ("tituloSlide", "Título do slide (px)", 20, 12, 34),
    ("textoSlide", "Texto do slide (px)", 15, 10, 24),
    ("musica", "Música em execução (px)", 16, 11, 26),
    ("status", "Status (px)", 14, 10, 22),
    ("botoes", "Botões (px)", 13, 10, 20),
    ("logoAltura", "Altura da logo (% da tela)", 18, 8, 30)
]

# ------------------------------------------------------------------
# Leitura / escrita do config.js (funções puras, testáveis sem GUI)
# ------------------------------------------------------------------
# ------------------------------------------------------------------
# Parser de verdade do objeto do config.js: lê só chaves/valores
# reais, ignorando o CONTEÚDO de strings e comentários. Sem isso,
# um texto anterior contendo o literal 'tamanhos: { hora: 44 }'
# (ou cores/textos/slides) contaminava a leitura dos blocos reais.
# Suporta, com segurança (sem executar código): concatenação de
# textos com + e expressão numérica simples (+ - * / % e
# parênteses), ex.: nome: "Mor" + "iá", volumeInicial: 40+40.
# O que ele NÃO entende (variável solta, função, ${} em crase,
# comparação etc.) NÃO cai em leitura por regex: levanta
# ConfigNaoEntendido e o editor avisa e recusa abrir/Aplicar/
# autosave até o config.js ser corrigido — nada truncado em
# silêncio nem contaminado pelo conteúdo de uma string.
# ------------------------------------------------------------------
class ConfigNaoEntendido(ValueError):
    """config.js fora do formato que o editor entende com segurança."""
def _pular_espaco_comentario(fonte, i):
    n = len(fonte)
    while i < n:
        if fonte[i] in " \t\r\n\ufeff":
            i += 1
        elif fonte.startswith("//", i):
            j = fonte.find("\n", i)
            i = n if j < 0 else j + 1
        elif fonte.startswith("/*", i):
            j = fonte.find("*/", i + 2)
            if j < 0:
                raise ValueError("comentário sem fechar")
            i = j + 2
        else:
            break
    return i


def _ler_string(fonte, i):
    aspas = fonte[i]
    n = len(fonte)
    j = i + 1
    while j < n:
        c = fonte[j]
        if c == "\\":
            j += 2
            continue
        if c == aspas:
            bruto = fonte[i:j + 1]
            if aspas == "`" and "${" in bruto.replace("\\${", ""):
                raise ValueError("texto em crase com ${...} não é suportado")
            if aspas == '"':
                try:
                    valor = json.loads(bruto)
                except Exception:
                    valor = None
                if valor is not None:
                    _recusar_surrogate_solto(valor)
                    return valor, j + 1
            return _desescapar(bruto[1:-1]), j + 1
        if c == "\n" and aspas != "`":
            raise ValueError("string sem fechar")
        j += 1
    raise ValueError("string sem fechar")


def _recusar_surrogate_solto(valor):
    if any(0xD800 <= ord(c) <= 0xDFFF for c in valor):
        raise ValueError("escape unicode com surrogate solto "
                         "(\\uD800-\\uDFFF sem o par) não é aceito")


def _desescapar(texto):
    """Desescapa string JS; escape \\u/\\x inválido RECUSA.

    Antes, "\\uZZZZ" virava o texto "uZZZZ" em silêncio. Agora
    \\u precisa de 4 hex (ou \\u{...} válido), \\x de 2 hex e
    par de surrogates precisa vir completo; fora disso levanta
    ValueError e o parse_config transforma em ConfigNaoEntendido.
    """
    saida = []
    i = 0
    simples = {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f",
               "v": "\v"}
    while i < len(texto):
        c = texto[i]
        if c != "\\":
            saida.append(c)
            i += 1
            continue
        if i + 1 >= len(texto):
            raise ValueError("escape incompleto no fim do texto")
        prox = texto[i + 1]
        if prox == "u":
            if i + 2 < len(texto) and texto[i + 2] == "{":
                fim = texto.find("}", i + 3)
                hexd = texto[i + 3:fim] if fim >= 0 else ""
                if fim < 0 or not hexd or \
                        not re.fullmatch(r"[0-9a-fA-F]+", hexd):
                    raise ValueError("escape \\u{...} inválido")
                codigo = int(hexd, 16)
                if codigo > 0x10FFFF or 0xD800 <= codigo <= 0xDFFF:
                    raise ValueError("escape \\u{%s} fora do unicode "
                                     "válido" % hexd)
                saida.append(chr(codigo))
                i = fim + 1
                continue
            hexd = texto[i + 2:i + 6]
            if len(hexd) != 4 or not re.fullmatch(r"[0-9a-fA-F]{4}", hexd):
                raise ValueError("escape \\u inválido (precisa de 4 "
                                 "dígitos hexadecimais): \\u%s" % hexd)
            codigo = int(hexd, 16)
            if 0xD800 <= codigo <= 0xDBFF:  # surrogate alto: exige o par
                par = texto[i + 6:i + 12]
                m = re.fullmatch(r"\\u([0-9a-fA-F]{4})", par)
                if not m or not (0xDC00 <= int(m.group(1), 16) <= 0xDFFF):
                    raise ValueError("escape unicode com surrogate "
                                     "solto (\\u%s sem o par)" % hexd)
                baixo = int(m.group(1), 16)
                saida.append(chr(0x10000 + ((codigo - 0xD800) << 10)
                                 + (baixo - 0xDC00)))
                i += 12
                continue
            if 0xDC00 <= codigo <= 0xDFFF:
                raise ValueError("escape unicode com surrogate solto "
                                 "(\\u%s sem o par)" % hexd)
            saida.append(chr(codigo))
            i += 6
            continue
        if prox == "x":
            hexd = texto[i + 2:i + 4]
            if len(hexd) != 2 or not re.fullmatch(r"[0-9a-fA-F]{2}", hexd):
                raise ValueError("escape \\x inválido (precisa de 2 "
                                 "dígitos hexadecimais): \\x%s" % hexd)
            saida.append(chr(int(hexd, 16)))
            i += 4
            continue
        if prox in "123456789" or (prox == "0" and i + 2 < len(texto)
                                   and texto[i + 2].isdigit()):
            raise ValueError("escape octal \\%s não é suportado; "
                             "use o caractere direto ou \\uXXXX" % prox)
        if prox == "0":
            saida.append("\0")
            i += 2
            continue
        if prox in "\n\r":  # continuação de linha
            i += 2
            if prox == "\r" and i < len(texto) and texto[i] == "\n":
                i += 1
            continue
        saida.append(simples.get(prox, prox))
        i += 2
    resultado = "".join(saida)
    _recusar_surrogate_solto(resultado)
    return resultado


def _numero_js(valor):
    if isinstance(valor, bool) or not isinstance(valor, (int, float)):
        return None
    return valor


def _texto_js(valor):
    if isinstance(valor, str):
        return valor
    if valor is True:
        return "true"
    if valor is False:
        return "false"
    if valor is None:
        return "null"
    if isinstance(valor, float) and valor == int(valor):
        return str(int(valor))
    return str(valor)


def _normalizar_numero(valor):
    if not math.isfinite(valor):
        raise ValueError("número fora do limite")
    return int(valor) if float(valor) == int(valor) else float(valor)


def _ler_primario(fonte, i, profundidade):
    i = _pular_espaco_comentario(fonte, i)
    if i >= len(fonte):
        raise ValueError("valor faltando")
    if profundidade > 60:
        raise ValueError("config.js aninhado demais")
    c = fonte[i]
    if c == "{":
        return _ler_objeto(fonte, i, profundidade + 1)
    if c == "[":
        return _ler_lista(fonte, i, profundidade + 1)
    if c in "\"'`":
        return _ler_string(fonte, i)
    if c == "(":
        valor, j = _ler_expressao(fonte, i + 1, profundidade + 1)
        j = _pular_espaco_comentario(fonte, j)
        if j >= len(fonte) or fonte[j] != ")":
            raise ValueError("esperava ')' em %d" % j)
        return valor, j + 1
    m = re.match(r"0[xX][0-9a-fA-F]+|0[bB][01]+|0[oO][0-7]+", fonte[i:])
    if m:
        return int(m.group(0), 0), i + m.end()
    m = re.match(r"(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?", fonte[i:])
    if m:
        return _normalizar_numero(float(m.group(0))), i + m.end()
    m = re.match(r"[A-Za-z_$][A-Za-z0-9_$]*", fonte[i:])
    if m:
        palavra = m.group(0)
        resto = i + m.end()
        if palavra == "true":
            return True, resto
        if palavra == "false":
            return False, resto
        if palavra in ("null", "undefined"):
            return None, resto
        raise ValueError("nome solto '%s' não é suportado no config.js "
                         "(use o valor entre aspas)" % palavra)
    raise ValueError("valor não reconhecido em %d" % i)


def _ler_fator(fonte, i, profundidade):
    i = _pular_espaco_comentario(fonte, i)
    if i < len(fonte) and fonte[i] in "+-!":
        sinal = fonte[i]
        valor, j = _ler_fator(fonte, i + 1, profundidade + 1)
        if sinal == "!":
            return (not valor), j
        numero = _numero_js(valor)
        if numero is None:
            raise ValueError("sinal %s só vale para número" % sinal)
        return _normalizar_numero(numero if sinal == "+" else -numero), j
    return _ler_primario(fonte, i, profundidade)


def _ler_termo(fonte, i, profundidade):
    valor, i = _ler_fator(fonte, i, profundidade)
    while True:
        j = _pular_espaco_comentario(fonte, i)
        if j >= len(fonte) or fonte[j] not in "*/%":
            return valor, i
        operador = fonte[j]
        direito, i = _ler_fator(fonte, j + 1, profundidade)
        a, b = _numero_js(valor), _numero_js(direito)
        if a is None or b is None:
            raise ValueError("'%s' só vale entre números" % operador)
        if operador == "*":
            valor = _normalizar_numero(a * b)
        elif b == 0:
            raise ValueError("divisão por zero no config.js")
        elif operador == "/":
            valor = _normalizar_numero(a / b)
        else:
            valor = _normalizar_numero(math.fmod(a, b))


def _ler_expressao(fonte, i, profundidade=0):
    """Texto concatenado com + ou conta simples, sem executar código."""
    valor, i = _ler_termo(fonte, i, profundidade)
    while True:
        j = _pular_espaco_comentario(fonte, i)
        if j >= len(fonte) or fonte[j] not in "+-":
            return valor, i
        operador = fonte[j]
        direito, i = _ler_termo(fonte, j + 1, profundidade)
        if operador == "+" and (isinstance(valor, str)
                                or isinstance(direito, str)):
            if isinstance(valor, (dict, list)) or \
                    isinstance(direito, (dict, list)):
                raise ValueError("não dá para concatenar bloco/lista")
            valor = _texto_js(valor) + _texto_js(direito)
            if len(valor) > 200000:
                raise ValueError("texto concatenado grande demais")
            continue
        a, b = _numero_js(valor), _numero_js(direito)
        if a is None or b is None:
            raise ValueError("'%s' só vale entre números ou textos"
                             % operador)
        valor = _normalizar_numero(a + b if operador == "+" else a - b)


def _ler_valor(fonte, i):
    return _ler_expressao(fonte, i)


def _ler_objeto(fonte, i, profundidade=0):
    objeto = {}
    i = _pular_espaco_comentario(fonte, i + 1)
    if i < len(fonte) and fonte[i] == "}":
        return objeto, i + 1
    while True:
        i = _pular_espaco_comentario(fonte, i)
        if i < len(fonte) and fonte[i] in "\"'`":
            chave, i = _ler_string(fonte, i)
        else:
            m = re.match(r"[A-Za-z_$][A-Za-z0-9_$]*", fonte[i:])
            if not m:
                raise ValueError("chave não reconhecida em %d" % i)
            chave, i = m.group(0), i + m.end()
        i = _pular_espaco_comentario(fonte, i)
        if i >= len(fonte) or fonte[i] != ":":
            raise ValueError("esperava ':' após %s" % chave)
        valor, i = _ler_expressao(fonte, i + 1, profundidade)
        objeto[chave] = valor  # chave repetida: vale a última (JS)
        i = _pular_espaco_comentario(fonte, i)
        if i < len(fonte) and fonte[i] == ",":
            i = _pular_espaco_comentario(fonte, i + 1)
            if i < len(fonte) and fonte[i] == "}":  # vírgula final
                return objeto, i + 1
            continue
        if i < len(fonte) and fonte[i] == "}":
            return objeto, i + 1
        raise ValueError("esperava ',' ou '}' em %d" % i)


def _ler_lista(fonte, i, profundidade=0):
    lista = []
    i = _pular_espaco_comentario(fonte, i + 1)
    if i < len(fonte) and fonte[i] == "]":
        return lista, i + 1
    while True:
        valor, i = _ler_expressao(fonte, i, profundidade)
        lista.append(valor)
        i = _pular_espaco_comentario(fonte, i)
        if i < len(fonte) and fonte[i] == ",":
            i = _pular_espaco_comentario(fonte, i + 1)
            if i < len(fonte) and fonte[i] == "]":
                return lista, i + 1
            continue
        if i < len(fonte) and fonte[i] == "]":
            return lista, i + 1
        raise ValueError("esperava ',' ou ']' em %d" % i)


def _ler_objeto_config(fonte):
    """Objeto de RADIO_CONFIG — e nada além dele (fail-closed).

    Aceita comentários e os prefixos window./globalThis./var/let/
    const. Código antes/depois (ex.: mudar um campo depois) faria
    o navegador ver outra coisa e o Aplicar apagar esse código em
    silêncio: recusa em vez de truncar.
    """
    n = len(fonte)
    i = _pular_espaco_comentario(fonte, 0)
    m = re.match(r"(?:window|globalThis)\s*\.|(?:var|let|const)\s+",
                 fonte[i:])
    if m:
        i = _pular_espaco_comentario(fonte, i + m.end())
    if not fonte.startswith("RADIO_CONFIG", i):
        raise ValueError("RADIO_CONFIG não encontrado no início do arquivo")
    i = _pular_espaco_comentario(fonte, i + len("RADIO_CONFIG"))
    if i >= n or fonte[i] != "=" or fonte.startswith("==", i):
        raise ValueError("esperava '=' após RADIO_CONFIG")
    valor, i = _ler_valor(fonte, i + 1)
    if not isinstance(valor, dict):
        raise ValueError("RADIO_CONFIG não é um objeto")
    i = _pular_espaco_comentario(fonte, i)
    if i < n and fonte[i] == ";":
        i = _pular_espaco_comentario(fonte, i + 1)
    if i < n:
        raise ValueError("há código depois do objeto RADIO_CONFIG")
    return valor


def parse_config(fonte):
    """Lê o config.js pelo parser de verdade (strings não contaminam).

    Concatenação de textos e conta numérica simples são entendidas.
    Fora disso, levanta ConfigNaoEntendido: o editor avisa e recusa
    Aplicar/autosave até corrigir — nunca lê por regex nem trunca.
    Campo conhecido presente com tipo incompatível (booleanos só
    bool, números só número finito, textos só string, cores/
    textos/tamanhos só objeto, slides só lista de objetos com
    campos tipados, null onde não cabe) também levanta: nada é
    normalizado nem apagado em silêncio. Campo ausente = padrão.
    """
    try:
        dados = _ler_objeto_config(fonte)
    except ConfigNaoEntendido:
        raise
    except Exception as exc:
        raise ConfigNaoEntendido(
            "Não entendi o config.js (%s). Corrija o arquivo ou volte "
            "ao formato gerado pelo editor; nada foi gravado." % exc)

    # Fail-closed de TIPOS: campo conhecido PRESENTE com tipo
    # incompatível levanta ConfigNaoEntendido — nunca vira padrão,
    # nunca é apagado/normalizado em silêncio (slides: {} não vira
    # lista vazia, autoplay: "false" não vira false, nome: 123 não
    # vira ""). Campo AUSENTE continua valendo o padrão.
    def nome_tipo(valor):
        if valor is None:
            return "null"
        if isinstance(valor, bool):
            return "true/false"
        if isinstance(valor, str):
            return "texto"
        if isinstance(valor, (int, float)):
            return "número"
        if isinstance(valor, list):
            return "lista"
        if isinstance(valor, dict):
            return "objeto"
        return type(valor).__name__

    def recusa(campo, esperado, valor):
        raise ConfigNaoEntendido(
            "Campo '%s' do config.js tem tipo errado: esperado %s, "
            "veio %s. Corrija o tipo ou apague a linha para valer o "
            "padrão; nada foi gravado." % (campo, esperado,
                                           nome_tipo(valor)))

    def texto(origem, chave, campo, padrao=""):
        if chave not in origem:
            return padrao
        valor = origem[chave]
        if not isinstance(valor, str):
            recusa(campo, "texto entre aspas", valor)
        return valor

    def numero(origem, chave, campo, padrao, inteiro=False):
        if chave not in origem:
            return padrao
        valor = origem[chave]
        if isinstance(valor, bool) or \
                not isinstance(valor, (int, float)) or \
                not math.isfinite(valor):
            recusa(campo, "número", valor)
        if inteiro:
            if float(valor) != int(valor):
                raise ConfigNaoEntendido(
                    "Campo '%s' do config.js precisa ser número "
                    "inteiro, veio %s. Corrija ou apague a linha "
                    "para valer o padrão; nada foi gravado."
                    % (campo, valor))
            return int(valor)
        return valor

    def booleano(chave, padrao):
        if chave not in dados:
            return padrao
        valor = dados[chave]
        if not isinstance(valor, bool):
            recusa(chave, "true ou false (sem aspas)", valor)
        return valor

    def bloco(chave):
        if chave not in dados:
            return {}
        valor = dados[chave]
        if not isinstance(valor, dict):
            recusa(chave, "objeto { ... }", valor)
        return valor

    conhecidos = set(CAMPOS_TEXTO) | {
        "volumeInicial", "autoplay", "mostrarRelogio",
        "mostrarTemperatura", "latitude", "longitude", "cores",
        "textos", "tamanhos", "slides"}
    desconhecidos = sorted(set(dados) - conhecidos)
    for bloco_nome, chaves in (
            ("cores", set(CORES)),
            ("textos", {c for c, _r, _p, _t in TEXTOS_TELA}),
            ("tamanhos", {c for c, _r, _p, _mi, _ma in TAMANHOS_TELA})):
        sub = dados.get(bloco_nome)
        if isinstance(sub, dict):
            desconhecidos += ["%s.%s" % (bloco_nome, c)
                              for c in sorted(set(sub) - chaves)]
    if isinstance(dados.get("slides"), list):
        for item in dados["slides"]:
            if isinstance(item, dict):
                desconhecidos += ["slides.%s" % c for c in sorted(
                    set(item) - {"imagem", "titulo", "texto", "link",
                                 "segundos"})]
    if desconhecidos:
        raise ConfigNaoEntendido(
            "O config.js tem campo(s) que o editor não conhece: %s. "
            "Aplicar apagaria isso em silêncio, então recusei — "
            "remova o campo ou edite o config.js na mão; nada foi "
            "gravado." % ", ".join(desconhecidos))

    cfg = {c: texto(dados, c, c) for c in CAMPOS_TEXTO}
    if "logo" not in dados:
        cfg["logo"] = "logo/logo.png"
    if "posicaoSlides" not in dados:
        cfg["posicaoSlides"] = "acima"
    elif cfg["posicaoSlides"] not in ("acima", "abaixo"):
        raise ConfigNaoEntendido(
            "Campo 'posicaoSlides' do config.js precisa ser "
            "\"acima\" ou \"abaixo\", veio %r. Corrija ou apague a "
            "linha para valer o padrão; nada foi gravado."
            % cfg["posicaoSlides"])
    cfg["volumeInicial"] = numero(dados, "volumeInicial",
                                  "volumeInicial", 80, inteiro=True)
    cfg["autoplay"] = booleano("autoplay", False)
    cfg["mostrarRelogio"] = booleano("mostrarRelogio", True)
    cfg["mostrarTemperatura"] = booleano("mostrarTemperatura", True)
    cfg["latitude"] = numero(dados, "latitude", "latitude", 0)
    cfg["longitude"] = numero(dados, "longitude", "longitude", 0)
    cores = bloco("cores")
    padrao_cor = {"fundo": "#0b1026", "fundo2": "#1b2450",
                  "destaque": "#f2c14e", "destaque2": "#d99a26",
                  "texto": "#ffffff", "textoSuave": "#c9cdea",
                  "cartao": ""}  # vazio = transparente (automático)
    cfg["cores"] = {c: texto(cores, c, "cores." + c, padrao_cor[c])
                    for c in CORES}
    textos = bloco("textos")
    # Texto presente (mesmo vazio) é preservado como está: quem
    # barra aplicar texto vazio é o validar(), sem trocar pelo
    # padrão em silêncio. Ausente = padrão.
    cfg["textos"] = {chave: texto(textos, chave, "textos." + chave,
                                  padrao)
                     for chave, _r, padrao, _t in TEXTOS_TELA}
    tamanhos = bloco("tamanhos")
    # Fora da faixa NÃO é cortado para o limite em silêncio: o
    # valor é preservado e o validar() barra Aplicar/autosave
    # até corrigir no editor.
    cfg["tamanhos"] = {
        chave: numero(tamanhos, chave, "tamanhos." + chave, padrao,
                      inteiro=True)
        for chave, _r, padrao, _mi, _ma in TAMANHOS_TELA}
    if "slides" not in dados:
        cfg["slides"] = []
    else:
        bruto_slides = dados["slides"]
        if not isinstance(bruto_slides, list):
            recusa("slides", "lista [ { ... }, ... ]", bruto_slides)
        slides = []
        for i, item in enumerate(bruto_slides, 1):
            if not isinstance(item, dict):
                recusa("slides[%d]" % i, "objeto { ... } do slide",
                       item)
            slides.append({
                "imagem": texto(item, "imagem",
                                "slides[%d].imagem" % i),
                "titulo": texto(item, "titulo",
                                "slides[%d].titulo" % i),
                "texto": texto(item, "texto",
                               "slides[%d].texto" % i),
                "link": texto(item, "link", "slides[%d].link" % i),
                "segundos": numero(item, "segundos",
                                   "slides[%d].segundos" % i, 6,
                                   inteiro=True),
            })
        cfg["slides"] = slides
    return cfg


def erro_config(fonte):
    """None se o editor entende o config.js; senão, o aviso (fail-closed)."""
    try:
        parse_config(fonte)
        return None
    except ConfigNaoEntendido as exc:
        return str(exc)


def gerar_config(cfg):
    """Gera o texto completo do config.js a partir do dicionário."""
    def q(v):
        return json.dumps(str(v), ensure_ascii=False)
    def inteiro(v, padrao):
        try:
            return int(float(v))
        except Exception:
            return padrao
    def real(v, campo, limite):
        # Inválido LEVANTA: latitude/longitude nunca viram 0 em
        # silêncio (0,0 só vale com temperatura desligada/ausente,
        # e quem barra 0,0 com temperatura ligada é o validar()).
        if isinstance(v, bool) or not isinstance(v, (int, float)) \
                or not math.isfinite(v) or not (-limite <= v <= limite):
            raise ValueError(
                "%s inválida: precisa ser número entre %d e %d."
                % (campo, -limite, limite))
        return repr(float(v))
    cores = cfg.get("cores", {})
    linhas_cores = ",\n".join(
        "    %s: %s" % (c, q(cores.get(c, "" if c == "cartao" else "#000000")))
        for c in CORES)
    blocos = []
    for s in cfg.get("slides", []):
        blocos.append(
            "    {\n"
            "      imagem: %s,\n      titulo: %s,\n      texto: %s,\n"
            "      link: %s,\n      segundos: %d\n    }"
            % (q(s.get("imagem", "")), q(s.get("titulo", "")),
               q(s.get("texto", "")), q(s.get("link", "")),
               inteiro(s.get("segundos", 6), 6)))
    slides_txt = ",\n".join(blocos)
    textos_cfg = cfg.get("textos", {})
    linhas_textos = ",\n".join(
        "    %s: %s" % (chave, q(textos_cfg.get(chave, padrao)))
        for chave, _r, padrao, _t in TEXTOS_TELA)
    tam_cfg = cfg.get("tamanhos", {})
    linhas_tamanhos = ",\n".join(
        "    %s: %d" % (chave, inteiro(tam_cfg.get(chave, padrao), padrao))
        for chave, _r, padrao, _mi, _ma in TAMANHOS_TELA)
    return (
        "// ============================================================\n"
        "//  CONFIGURAÇÃO DA RÁDIO — edite pelo Editar_App.pyw (raiz do\n"
        "//  projeto, prévia ao vivo) ou direto neste arquivo.\n"
        "//  LOGO: clicar na logo abre o campo site (site oficial).\n"
        "//  STREAM: precisa começar com https:// para tocar no celular.\n"
        "//  REDES: campo vazio = ícone escondido. WHATSAPP: só números\n"
        "//  com DDI e DDD. Nunca cole senha de painel aqui: repositório\n"
        "//  público expõe tudo o que estiver neste arquivo.\n"
        "// ============================================================\n\n"
        "window.RADIO_CONFIG = {\n"
        "  nome: %s,\n  slogan: %s,\n  cidade: %s,\n  logo: %s,\n\n"
        "  // Cores do aplicativo (formato #RRGGBB).\n"
        "  cores: {\n%s\n  },\n\n"
        "  streamUrl: %s,\n\n"
        "  // Volume ao abrir o app: de 0 a 100 (iPhone ignora).\n"
        "  volumeInicial: %d,\n\n"
        "  // Autoplay: true tenta tocar sozinho ao abrir. O navegador\n"
        "  // pode bloquear som sem toque; aí o primeiro toque inicia.\n"
        "  autoplay: %s,\n\n"
        "  // Música em execução: vazio = procura sozinho no servidor\n"
        "  // do stream (Icecast/Shoutcast). Sem título real, esconde.\n"
        "  musicaAtualUrl: %s,\n\n"
        "  // Faixa abaixo da logo: hora certa, calendário, temperatura.\n"
        "  mostrarRelogio: %s,\n  mostrarTemperatura: %s,\n"
        "  latitude: %s,\n  longitude: %s,\n\n"
        "  whatsapp: %s,\n  site: %s,\n  instagram: %s,\n"
        "  facebook: %s,\n  youtube: %s,\n  tiktok: %s,\n\n"
        "  // Posição dos slides: \"acima\" ou \"abaixo\" do play.\n"
        "  posicaoSlides: %s,\n\n"
        "  // Textos da tela ({nome}/{slogan}/{minutos}/{segundos}/\n"
        "  // {link}/{imagem} trocam sozinhos).\n"
        "  textos: {\n%s\n  },\n\n"
        "  // Tamanhos da tela em px (logoAltura em %% da altura).\n"
        "  tamanhos: {\n%s\n  },\n\n"
        "  // Slides de comerciais/anunciantes e avisos.\n"
        "  slides: [\n%s\n  ]\n};\n"
        % (q(cfg["nome"]), q(cfg["slogan"]), q(cfg["cidade"]), q(cfg["logo"]),
           linhas_cores, q(cfg["streamUrl"]), inteiro(cfg["volumeInicial"], 80),
           "true" if cfg["autoplay"] else "false", q(cfg["musicaAtualUrl"]),
           "true" if cfg["mostrarRelogio"] else "false",
           "true" if cfg["mostrarTemperatura"] else "false",
           real(cfg["latitude"], "Latitude", 90),
           real(cfg["longitude"], "Longitude", 180),
           q(cfg["whatsapp"]), q(cfg["site"]), q(cfg["instagram"]),
           q(cfg["facebook"]), q(cfg["youtube"]), q(cfg["tiktok"]),
           q(cfg["posicaoSlides"]), linhas_textos, linhas_tamanhos,
           slides_txt))


def validar(cfg, raiz=None, pendentes=None):
    """Devolve lista de problemas (vazia = tudo certo para aplicar)."""
    erros = []
    if not str(cfg.get("nome", "")).strip():
        erros.append("Nome da rádio está vazio.")
    if len(str(cfg.get("nome", ""))) > 60:
        erros.append("Nome da rádio muito longo (máximo 60 caracteres).")
    if len(str(cfg.get("slogan", ""))) > 80:
        erros.append("Slogan muito longo (máximo 80 caracteres).")
    if len(str(cfg.get("cidade", ""))) > 60:
        erros.append("Cidade muito longa (máximo 60 caracteres).")
    def caminho_local_ok(v):
        return bool(v) and "\\" not in v and not v.startswith(("/", "//")) \
            and ".." not in v.split("/") and ":" not in v.split("/")[0]
    logo = str(cfg.get("logo", "")).strip()
    if not logo:
        erros.append("Logo está vazia: escolha a logo (PNG) no editor.")
    if logo:
        pl = urlparse(logo)
        if pl.scheme in ("http", "https") or "://" in logo:
            erros.append(
                "Logo precisa ser arquivo local PNG (ex.: "
                "logo/logo.png), não endereço da internet: é dela "
                "que o editor gera os ícones e a imagem de "
                "compartilhamento ao publicar. Use 'Trocar logo…' "
                "e escolha o PNG no computador.")
        elif not caminho_local_ok(logo):
            erros.append("Logo precisa ser caminho local sem ../ (ex.: logo/logo.png).")
        elif not logo.lower().endswith(".png"):
            erros.append("Logo precisa ser arquivo .png de verdade "
                         "(ex.: logo/logo.png) — extensão trocada "
                         "não gera ícones.")
    def url_https(campo, rotulo, obrigatorio=False):
        v = str(cfg.get(campo, "")).strip()
        if not v:
            if obrigatorio:
                erros.append(rotulo + " está vazio.")
            return
        p = urlparse(v)
        if p.scheme != "https" or not p.netloc or " " in v or \
                not re.fullmatch(r"[A-Za-z0-9.-]+(:\d+)?", p.netloc.split("@")[-1]):
            # Sem ecoar a URL: pode conter token.
            erros.append(rotulo + " precisa ser https:// válido, sem espaços.")
        elif p.username or p.password:
            erros.append(rotulo + " não pode conter senha embutida.")
    url_https("streamUrl", "Endereço do streaming", obrigatorio=True)
    url_https("site", "Site oficial")
    url_https("musicaAtualUrl", "Endereço da música em execução")
    for campo, rotulo in [("instagram", "Instagram"), ("facebook", "Facebook"),
                          ("youtube", "YouTube"), ("tiktok", "TikTok")]:
        url_https(campo, rotulo)
    whats = re.sub(r"\D", "", str(cfg.get("whatsapp", "")))
    if whats and re.fullmatch(r"(\d)\1+", whats):
        erros.append("WhatsApp parece fictício (dígito repetido).")
    elif whats and not (12 <= len(whats) <= 15):
        erros.append("WhatsApp precisa ter DDI+DDD+número (12 a 15 dígitos).")
    for c in CORES:
        if c == "cartao" and cfg.get("cores", {}).get(c, "") == "":
            continue  # automático
        if not re.fullmatch(r"#[0-9a-fA-F]{6}", str(cfg.get("cores", {}).get(c, ""))):
            erros.append("Cor '%s' fora do formato #RRGGBB." % ROTULOS_COR[c])
    volume = cfg.get("volumeInicial", 80)
    if isinstance(volume, bool) or not isinstance(volume, int) or \
            not (0 <= volume <= 100):
        erros.append("Volume inicial precisa ser número inteiro "
                     "entre 0 e 100 (digitado: %s)." % resumo_digitado(volume))
    if cfg.get("posicaoSlides", "acima") not in ("acima", "abaixo"):
        erros.append("Posição dos slides precisa ser \"acima\" ou "
                     "\"abaixo\".")
    # Lat/lon SEMPRE numéricas/finitas/na faixa, mesmo com a
    # temperatura desligada: inválida nunca vira 0. 0,0 só vale
    # com temperatura desligada/ausente.
    lat, lon = cfg.get("latitude"), cfg.get("longitude")
    def coord_ok(v, limite):
        return not isinstance(v, bool) and \
            isinstance(v, (int, float)) and math.isfinite(v) and \
            -limite <= v <= limite
    if not coord_ok(lat, 90):
        erros.append("Latitude inválida: precisa ser número "
                     "entre -90 e 90 (digitado: %s; não vira 0 "
                     "sozinha)." % resumo_digitado(lat))
    if not coord_ok(lon, 180):
        erros.append("Longitude inválida: precisa ser número "
                     "entre -180 e 180 (digitado: %s; não vira 0 "
                     "sozinha)." % resumo_digitado(lon))
    if cfg.get("mostrarTemperatura") and coord_ok(lat, 90) and \
            coord_ok(lon, 180) and lat == 0 and lon == 0:
        erros.append("Coordenadas da temperatura inválidas "
                     "(latitude/longitude 0,0 com temperatura ligada).")
    textos_cfg = cfg.get("textos", {})
    if not isinstance(textos_cfg, dict):
        erros.append("Textos da tela inválidos.")
        textos_cfg = {}
    for chave, rotulo, _padrao, teto in TEXTOS_TELA:
        valor = textos_cfg.get(chave, "")
        if not isinstance(valor, str) or not valor.strip():
            erros.append("Texto '%s' está vazio." % rotulo)
        elif len(valor) > teto:
            erros.append("Texto '%s' muito longo (máximo %d caracteres)."
                         % (rotulo, teto))
        elif any(ord(c) < 32 or ord(c) == 127 for c in valor):
            erros.append("Texto '%s' tem caractere de controle." % rotulo)
    tam_cfg = cfg.get("tamanhos", {})
    if not isinstance(tam_cfg, dict):
        erros.append("Tamanhos da tela inválidos.")
        tam_cfg = {}
    for chave, rotulo, _padrao, minimo, maximo in TAMANHOS_TELA:
        valor = tam_cfg.get(chave)
        if isinstance(valor, bool) or not isinstance(valor, int) \
                or not (minimo <= valor <= maximo):
            erros.append("Tamanho '%s' precisa estar entre %d e %d "
                         "(digitado: %s)."
                         % (rotulo, minimo, maximo,
                            resumo_digitado(valor)))
    if logo and "://" not in logo and raiz is not None and \
            caminho_local_ok(logo):
        origem_logo = None
        if pendentes and logo in pendentes:
            origem_logo = Path(pendentes[logo])
        elif (Path(raiz) / logo).exists():
            origem_logo = Path(raiz) / logo
        if origem_logo is None or not origem_logo.exists():
            erros.append("Logo '%s' não existe na pasta." % logo)
        else:
            try:
                dados_logo = _ler_imagem_arquivo(origem_logo, "Logo")
            except (ValueError, OSError) as exc:
                erros.append(str(exc))
            else:
                erros += validar_imagem_bytes(
                    dados_logo, "Logo", formatos=("png",),
                    max_lado=LOGO_MAX_LADO,
                    max_pixels=LOGO_MAX_PIXELS,
                    extensao=Path(logo).suffix.lower())
    if len(cfg.get("slides", [])) > 30:
        erros.append("Máximo de 30 slides.")
    for i, s in enumerate(cfg.get("slides", []), 1):
        segundos = s.get("segundos", 6)
        if isinstance(segundos, bool) or not isinstance(segundos, int) \
                or not (3 <= segundos <= 30):
            erros.append("Slide %d: segundos precisa ser número "
                         "inteiro entre 3 e 30 (digitado: %s)."
                         % (i, resumo_digitado(segundos)))
        for campo_slide, rotulo_slide, teto_slide in (
                ("titulo", "título", 120), ("texto", "texto", 240)):
            valor_slide = s.get(campo_slide, "")
            if not isinstance(valor_slide, str):
                erros.append("Slide %d: %s precisa ser texto."
                             % (i, rotulo_slide))
            elif len(valor_slide) > teto_slide:
                erros.append("Slide %d: %s muito longo (máximo %d "
                             "caracteres)." % (i, rotulo_slide,
                                               teto_slide))
            elif any(ord(c) < 32 or ord(c) == 127
                     for c in valor_slide):
                erros.append("Slide %d: %s tem caractere de "
                             "controle." % (i, rotulo_slide))
        imagem = str(s.get("imagem", "")).strip()
        if imagem:
            pi = urlparse(imagem)
            if pi.scheme in ("http", "https"):
                if pi.scheme != "https" or pi.username or pi.password:
                    erros.append("Slide %d: imagem externa precisa ser https:// sem senha embutida." % i)
            elif not caminho_local_ok(imagem):
                erros.append("Slide %d: imagem precisa ser caminho local sem ../ (ex.: slides/foto.png)." % i)
            elif Path(imagem).suffix.lower() not in (
                    ".png", ".jpg", ".jpeg", ".webp"):
                erros.append("Slide %d: foto precisa terminar em "
                             ".png, .jpg, .jpeg ou .webp, combinando "
                             "com o formato real do arquivo." % i)
        if imagem and "://" not in imagem and raiz is not None and \
                caminho_local_ok(imagem):
            origem_img = None
            if pendentes and imagem in pendentes:
                origem_img = Path(pendentes[imagem])
            elif (Path(raiz) / imagem).exists():
                origem_img = Path(raiz) / imagem
            if origem_img is None or not origem_img.exists():
                erros.append("Slide %d: foto '%s' não existe na pasta."
                             % (i, imagem))
            else:
                try:
                    dados_img = _ler_imagem_arquivo(
                        origem_img, "Foto do slide %d" % i)
                except (ValueError, OSError) as exc:
                    erros.append("Slide %d: %s" % (i, exc))
                else:
                    erros += ["Slide %d: %s" % (i, e) for e in
                              validar_imagem_bytes(
                                  dados_img, "foto do slide",
                                  max_lado=SLIDE_MAX_LADO,
                                  max_pixels=SLIDE_MAX_PIXELS,
                                  extensao=Path(imagem).suffix.lower())]
        link = str(s.get("link", "")).strip()
        if link:
            p = urlparse(link)
            if p.scheme != "https" or p.username or p.password:
                erros.append("Slide %d: link precisa ser https:// sem senha." % i)
    return erros



# ------------------------------------------------------------------
# Imagens: validação real (magic bytes/dimensões/peso) e geração
# de ícones + og a partir da logo PNG, só com a biblioteca padrão.
# ------------------------------------------------------------------
def _info_png(dados):
    """PNG íntegro: chunks, CRC, IHDR primeiro, IDAT e IEND no fim."""
    if dados[:8] != b"\x89PNG\r\n\x1a\n":
        return None
    pos, w, h, viu_idat, primeiro = 8, None, None, False, True
    while pos + 8 <= len(dados):
        tam = struct.unpack(">I", dados[pos:pos+4])[0]
        nome = dados[pos+4:pos+8]
        if tam > len(dados) or pos + 12 + tam > len(dados):
            return None  # chunk truncado
        corpo = dados[pos+8:pos+8+tam]
        crc = struct.unpack(">I", dados[pos+8+tam:pos+12+tam])[0]
        if zlib.crc32(nome + corpo) & 0xffffffff != crc:
            return None
        if primeiro and nome != b"IHDR":
            return None
        primeiro = False
        if nome == b"IHDR":
            if tam != 13 or w is not None:
                return None
            w, h, bits, tipo, comp, filtro, inter = \
                struct.unpack(">IIBBBBB", corpo)
            if not w or not h or comp or filtro or inter not in (0, 1):
                return None
            if tipo not in (0, 2, 3, 4, 6) or bits not in (1, 2, 4, 8, 16):
                return None
        elif nome == b"IDAT":
            viu_idat = True
        elif nome == b"IEND":
            if tam or not viu_idat or pos + 12 + tam != len(dados):
                return None  # truncado ou lixo depois do IEND
            return ("png", w, h)
        pos += 12 + tam
    return None  # sem IEND: truncado

def _info_jpeg(dados):
    """JPEG íntegro: marcadores, SOF com dimensões, SOS e EOI no fim."""
    if dados[:2] != b"\xff\xd8":
        return None
    i, dims = 2, None
    while i < len(dados):
        if dados[i] != 0xFF:
            return None
        while i < len(dados) and dados[i] == 0xFF:
            i += 1  # preenchimento
        if i >= len(dados):
            return None
        marca = dados[i]; i += 1
        if marca == 0xD9:  # EOI antes do SOS: sem imagem
            return None
        if marca == 0x01 or 0xD0 <= marca <= 0xD7:
            continue  # marcador sem corpo
        if i + 2 > len(dados):
            return None
        tam = struct.unpack(">H", dados[i:i+2])[0]
        if tam < 2 or i + tam > len(dados):
            return None  # segmento truncado
        if marca in (0xC0, 0xC1, 0xC2):
            if tam < 7:
                return None
            h, w = struct.unpack(">HH", dados[i+3:i+7])
            if not w or not h:
                return None
            dims = (w, h)
        elif marca == 0xDA:  # SOS: varre a entropia até o EOI
            if dims is None:
                return None
            j = i + tam
            while j < len(dados):
                if dados[j] != 0xFF:
                    j += 1; continue
                if j + 1 >= len(dados):
                    return None
                prox = dados[j+1]
                if prox == 0x00 or 0xD0 <= prox <= 0xD7:
                    j += 2; continue  # FF escapado / restart
                if prox == 0xFF:
                    j += 1; continue
                if prox == 0xD9:
                    if j + 2 != len(dados):
                        return None  # lixo depois do EOI
                    return ("jpeg", dims[0], dims[1])
                # Outro marcador (JPEG progressivo: DHT/SOS de
                # novo): volta ao laço de marcadores daqui.
                i = j
                break
            else:
                return None  # sem EOI: truncado
            continue
        i += tam
    return None

def _info_webp(dados):
    """WebP íntegro: RIFF do tamanho exato e dimensões VP8/VP8L/VP8X."""
    if len(dados) < 21 or dados[:4] != b"RIFF" or dados[8:12] != b"WEBP":
        return None
    if struct.unpack("<I", dados[4:8])[0] != len(dados) - 8:
        return None  # RIFF truncado ou com lixo
    pos, dims = 12, None
    while pos + 8 <= len(dados):
        nome = dados[pos:pos+4]
        tam = struct.unpack("<I", dados[pos+4:pos+8])[0]
        if pos + 8 + tam > len(dados):
            return None  # chunk truncado
        corpo = dados[pos+8:pos+8+tam]
        if dims is None and nome == b"VP8X":
            if tam < 10:
                return None
            dims = (int.from_bytes(corpo[4:7], "little") + 1,
                    int.from_bytes(corpo[7:10], "little") + 1)
        elif dims is None and nome == b"VP8L":
            if tam < 5 or corpo[0] != 0x2F:
                return None
            bits = int.from_bytes(corpo[1:5], "little")
            dims = ((bits & 0x3FFF) + 1, ((bits >> 14) & 0x3FFF) + 1)
        elif dims is None and nome == b"VP8 ":
            if tam < 10 or corpo[3:6] != b"\x9d\x01\x2a":
                return None
            w = struct.unpack("<H", corpo[6:8])[0] & 0x3FFF
            h = struct.unpack("<H", corpo[8:10])[0] & 0x3FFF
            if not w or not h:
                return None
            dims = (w, h)
        pos += 8 + tam + (tam & 1)  # chunk ímpar tem 1 byte de pad
    if dims is None or pos > len(dados) + 1:
        return None
    return ("webp", dims[0], dims[1])

def info_imagem(dados):
    """(formato, largura, altura) pelos bytes reais, ou None.

    Estrutura conferida: imagem truncada/corrompida devolve None."""
    try:
        if dados[:8] == b"\x89PNG\r\n\x1a\n":
            return _info_png(dados)
        if dados[:2] == b"\xff\xd8":
            return _info_jpeg(dados)
        if dados[:4] == b"RIFF":
            return _info_webp(dados)
        if dados[:6] in (b"GIF87a", b"GIF89a") and len(dados) > 10:
            w, h = struct.unpack("<HH", dados[6:10])
            return ("gif", w, h) if w and h else None
    except Exception:
        return None
    return None

def validar_imagem_bytes(dados, rotulo, formatos=("png", "jpeg", "webp"),
                         max_lado=SLIDE_MAX_LADO,
                         max_pixels=SLIDE_MAX_PIXELS, extensao=None):
    """Peso, formato real íntegro, extensão × bytes e teto de
    dimensão/pixels — tudo ANTES de qualquer decodificação."""
    erros = []
    if len(dados) > PESO_MAX_IMAGEM:
        erros.append("%s pesa %.1f MB (máximo 2 MB): reduza a imagem "
                     "antes — o ouvinte baixa esse arquivo."
                     % (rotulo, len(dados) / 1048576))
    info = info_imagem(dados)
    if not info or info[0] not in formatos:
        erros.append("%s não é imagem íntegra nos formatos aceitos "
                     "(%s) — arquivo truncado/corrompido ou formato "
                     "trocado; confira o arquivo escolhido."
                     % (rotulo, "/".join(formatos)))
        return erros
    if extensao is not None and \
            extensao.lower() not in EXTENSOES_IMAGEM.get(info[0], ()):
        erros.append("%s: extensão %s não combina com o formato "
                     "real (%s) — renomeie/exporte de verdade, sem "
                     "só trocar a extensão."
                     % (rotulo, extensao or "(sem extensão)", info[0]))
    if info[1] < 100 or info[2] < 60:
        erros.append("%s é pequena demais (%dx%d): vai ficar borrada."
                     % (rotulo, info[1], info[2]))
    if info[1] > max_lado or info[2] > max_lado or \
            info[1] * info[2] > max_pixels:
        erros.append("%s é grande demais (%dx%d): máximo %d px por "
                     "lado e %.0f megapixels — reduza a imagem antes."
                     % (rotulo, info[1], info[2], max_lado,
                        max_pixels / 1000000))
    return erros

def _png_decodificar(dados):
    """PNG -> (largura, altura, bytes RGB). Suporta os tipos comuns
    (cinza, RGB, paleta, alfa; 8/16 bits; entrelaçado Adam7).

    Teto de dimensão/pixels pelo IHDR ANTES de descomprimir e
    descompressão com teto do tamanho esperado: logo gigante de
    arquivo pequeno não trava nem estoura a memória."""
    if dados[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("logo não é PNG")
    if len(dados) < 33 or dados[12:16] != b"IHDR":
        raise ValueError("logo PNG truncada (sem IHDR)")
    w, h = struct.unpack(">II", dados[16:24])
    if not w or not h or w > LOGO_MAX_LADO or h > LOGO_MAX_LADO or \
            w * h > LOGO_MAX_PIXELS:
        raise ValueError(
            "logo grande demais (%dx%d): máximo %d px por lado e "
            "%.0f megapixels — reduza a logo antes."
            % (w, h, LOGO_MAX_LADO, LOGO_MAX_PIXELS / 1000000))
    if _info_png(dados) is None:
        raise ValueError("logo PNG truncada ou corrompida")
    pos, idat, paleta, trns = 8, b"", None, None
    bits = tipo = inter = None
    while pos + 8 <= len(dados):
        tam = struct.unpack(">I", dados[pos:pos+4])[0]
        nome = dados[pos+4:pos+8]
        corpo = dados[pos+8:pos+8+tam]
        if nome == b"IHDR":
            w, h, bits, tipo, _c, _f, inter = struct.unpack(">IIBBBBB", corpo)
        elif nome == b"PLTE":
            paleta = corpo
        elif nome == b"tRNS":
            trns = corpo
        elif nome == b"IDAT":
            idat += corpo
        elif nome == b"IEND":
            break
        pos += 12 + tam
    canais = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(tipo)
    if not canais or (bits not in (8, 16)
                      and not (tipo == 3 and bits in (1, 2, 4))):
        raise ValueError("PNG em formato não suportado p/ gerar ícones; "
                         "salve a logo como PNG comum (RGB/RGBA)")
    if tipo == 3 and not paleta:
        raise ValueError("logo PNG de paleta sem PLTE")
    passes = [(0, 0, 1, 1)] if not inter else [
        (0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4),
        (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
    esperado = 0
    for x0, y0, dx, dy in passes:
        pw = max(0, (w - x0 + dx - 1) // dx)
        ph = max(0, (h - y0 + dy - 1) // dy)
        if pw and ph:
            esperado += ph * (1 + (pw * canais * bits + 7) // 8)
    try:
        decomp = zlib.decompressobj()
        bruto = decomp.decompress(idat, esperado + 1)
    except zlib.error:
        raise ValueError("logo PNG corrompida (dados não descomprimem)")
    if len(bruto) != esperado or decomp.unconsumed_tail:
        raise ValueError("logo PNG truncada ou com dados a mais "
                         "do que as dimensões declaram")
    rgb = bytearray(b"\xff" * (w * h * 3))
    offset = 0
    bytes_px = max(1, canais * bits // 8)
    for x0, y0, dx, dy in passes:
        pw = max(0, (w - x0 + dx - 1) // dx)
        ph = max(0, (h - y0 + dy - 1) // dy)
        if not pw or not ph:
            continue
        linha_bytes = (pw * canais * bits + 7) // 8
        anterior = bytearray(linha_bytes)
        for py in range(ph):
            filtro = bruto[offset]; offset += 1
            if filtro > 4:
                raise ValueError("logo PNG corrompida (filtro inválido)")
            linha = bytearray(bruto[offset:offset+linha_bytes]); offset += linha_bytes
            for i in range(linha_bytes):
                a = linha[i-bytes_px] if i >= bytes_px else 0
                b = anterior[i]
                c = anterior[i-bytes_px] if i >= bytes_px else 0
                if filtro == 1: linha[i] = (linha[i] + a) & 255
                elif filtro == 2: linha[i] = (linha[i] + b) & 255
                elif filtro == 3: linha[i] = (linha[i] + (a + b) // 2) & 255
                elif filtro == 4:
                    p = a + b - c
                    pa, pb, pc = abs(p-a), abs(p-b), abs(p-c)
                    pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                    linha[i] = (linha[i] + pr) & 255
            anterior = linha
            y = y0 + py * dy
            for px in range(pw):
                x = x0 + px * dx
                if tipo == 3:
                    if bits == 8:
                        idx = linha[px]
                    else:
                        por_byte = 8 // bits
                        byte = linha[px // por_byte]
                        desloc = 8 - bits * (px % por_byte + 1)
                        idx = (byte >> desloc) & ((1 << bits) - 1)
                    if idx * 3 + 2 >= len(paleta):
                        raise ValueError("logo PNG corrompida "
                                         "(cor fora da paleta)")
                    r, g, bb = paleta[idx*3:idx*3+3]
                    alfa = trns[idx] if trns and idx < len(trns) else 255
                else:
                    base = px * canais * (bits // 8)
                    passo = bits // 8
                    vals = [linha[base + k*passo] for k in range(canais)]
                    if tipo == 0: r = g = bb = vals[0]; alfa = 255
                    elif tipo == 4: r = g = bb = vals[0]; alfa = vals[1]
                    elif tipo == 2: r, g, bb = vals; alfa = 255
                    else: r, g, bb, alfa = vals
                o = (y * w + x) * 3
                rgb[o] = (r * alfa + 255 * (255 - alfa)) // 255
                rgb[o+1] = (g * alfa + 255 * (255 - alfa)) // 255
                rgb[o+2] = (bb * alfa + 255 * (255 - alfa)) // 255
    return w, h, bytes(rgb)

def _png_codificar(w, h, rgb):
    def chunk(nome, corpo):
        return (struct.pack(">I", len(corpo)) + nome + corpo +
                struct.pack(">I", zlib.crc32(nome + corpo) & 0xffffffff))
    linhas = b"".join(b"\x00" + rgb[y*w*3:(y+1)*w*3] for y in range(h))
    return (b"\x89PNG\r\n\x1a\n" +
            chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(linhas, 9)) + chunk(b"IEND", b""))

def _redimensionar(w, h, rgb, nw, nh):
    saida = bytearray(nw * nh * 3)
    for y in range(nh):
        sy = min(h - 1, int((y + 0.5) * h / nh))
        for x in range(nw):
            sx = min(w - 1, int((x + 0.5) * w / nw))
            o, s = (y * nw + x) * 3, (sy * w + sx) * 3
            saida[o:o+3] = rgb[s:s+3]
    return bytes(saida)

def gerar_icones_e_og(logo_bytes):
    """dict caminho_relativo -> bytes PNG: ícones + og 1200x628."""
    w, h, rgb = _png_decodificar(logo_bytes)
    def tela(W, H, fracao):
        escala = min(W * fracao / w, H * fracao / h)
        nw, nh = max(1, int(w * escala)), max(1, int(h * escala))
        mini = _redimensionar(w, h, rgb, nw, nh)
        fundo = bytearray(b"\xff" * (W * H * 3))
        ox, oy = (W - nw) // 2, (H - nh) // 2
        for y in range(nh):
            o = ((oy + y) * W + ox) * 3
            fundo[o:o+nw*3] = mini[y*nw*3:(y+1)*nw*3]
        return _png_codificar(W, H, bytes(fundo))
    return {
        "icons/icon-192.png": tela(192, 192, 0.92),
        "icons/icon-512.png": tela(512, 512, 0.92),
        "icons/maskable-512.png": tela(512, 512, 0.60),
        "icons/apple-touch-icon.png": tela(180, 180, 0.92),
        "icons/favicon-64.png": tela(64, 64, 0.94),
        "og.png": tela(1200, 628, 0.90),
    }

# Lista branca do zip de publicação: SÓ estes arquivos do app.
# Nada de varrer a pasta (.env, notas, backup, editor, symlink fora).
ARQUIVOS_PUBLICAR = ["index.html", "player.html", "style.css", "app.js", "config.js",
                     "manifest.webmanifest", "sw.js", "og.png",
                     "icons/icon-192.png", "icons/icon-512.png",
                     "icons/maskable-512.png", "icons/apple-touch-icon.png",
                     "icons/favicon-64.png"]
def arquivos_publicar(cfg):
    lista = list(ARQUIVOS_PUBLICAR)
    logo = str(cfg.get("logo", "")).strip()
    if logo and "://" not in logo:
        lista.append(logo)
    for s in cfg.get("slides", []):
        img = str(s.get("imagem", "")).strip()
        if img and "://" not in img and img not in lista:
            lista.append(img)
    return lista

def _gravar_atomico(caminho, dados):
    caminho.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(caminho.parent), suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(dados); f.flush(); os.fsync(f.fileno())
        os.replace(tmp, caminho)
    except Exception:
        try: os.unlink(tmp)
        except Exception: pass
        raise

# ------------------------------------------------------------------
# Aplicar / descartar (sem GUI)
# ------------------------------------------------------------------
def _bump_cache_texto(texto):
    def sobe(m):
        return '%s%d%s' % (m.group(1), int(m.group(2)) + 1, m.group(3))
    novo, n = re.subn(r'(const CACHE = "[^"]*-v)(\d+)(";)', sobe, texto, count=1)
    return novo if n else texto


def _nome_zip_seguro(nome):
    """Nome de arquivo seguro e legível: acento vira letra sem acento
    (Moriá -> Moria), resto vira _. Declarado no manual."""
    sem_acento = unicodedata.normalize("NFKD", str(nome)).encode("ascii", "ignore").decode()
    base = re.sub(r"[^A-Za-z0-9]+", "_", sem_acento).strip("_")
    return (base or "Radio") + "_publicar.zip"


def _preparar_manifest_e_index(raiz, cfg):
    """Devolve dict caminho->texto novo, sem gravar nada."""
    novos = {}
    manifest = raiz / "manifest.webmanifest"
    if manifest.exists():
        dados = json.loads(_decodificar_texto(
            _ler_bytes_limitado(manifest, 4 * 1024 * 1024,
                                "manifest.webmanifest"),
            "manifest.webmanifest")[0])
        dados["name"] = cfg["nome"]
        dados["short_name"] = cfg["nome"].split(" FM")[0] + " FM" \
            if " FM" in cfg["nome"] else cfg["nome"][:20]
        dados["description"] = ("Ouça a %s ao vivo. %s"
                                % (cfg["nome"], cfg["slogan"])).strip()
        fundo = cfg["cores"].get("fundo", "")
        if re.fullmatch(r"#[0-9a-fA-F]{6}", fundo):
            dados["background_color"] = fundo
            dados["theme_color"] = fundo
        texto = json.dumps(dados, ensure_ascii=False, indent=2) + "\n"
        # Nome com </script> etc. nunca sai cru, nem no manifest.
        novos[manifest] = texto.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    index = raiz / "index.html"
    if index.exists():
        pagina = _decodificar_texto(
            _ler_bytes_limitado(index, 4 * 1024 * 1024, "index.html"),
            "index.html")[0]
        nome_html = html.escape(str(cfg["nome"]), quote=False)
        # Reposição por função: nome com \\g<1> não é interpretado.
        pagina = re.sub(r"<title>.*?</title>",
                        lambda m: "<title>%s — Ouça ao vivo</title>" % nome_html,
                        pagina, count=1)
        pagina = re.sub(r'(<h1 class="sr-only">).*?(</h1>)',
                        lambda m: m.group(1) + nome_html + m.group(2),
                        pagina, count=1)
        nome_attr = html.escape(str(cfg["nome"]), quote=True)
        slogan_attr = html.escape(str(cfg["slogan"]), quote=True)
        def meta(pagina, padrao, valor):
            return re.sub(padrao, lambda m: m.group(1) +
                          html.escape(str(valor), quote=True) + m.group(2),
                          pagina, count=1)
        pagina = meta(pagina, r'(<meta name="description" content=")[^"]*(")',
                      "Ouça a %s ao vivo no celular ou no computador. %s"
                      % (cfg["nome"], cfg["slogan"]))
        pagina = meta(pagina, r'(<meta name="apple-mobile-web-app-title" content=")[^"]*(")',
                      cfg["nome"])
        pagina = meta(pagina, r'(<meta property="og:title" content=")[^"]*(")',
                      "%s — Ouça ao vivo" % cfg["nome"])
        pagina = meta(pagina, r'(<meta property="og:description" content=")[^"]*(")',
                      "%s Toque e ouça ao vivo." % cfg["slogan"])
        pagina = re.sub(r'(<img class="logo" id="radioLogo" src=")[^"]*(" alt=")[^"]*(")',
                        lambda m: m.group(1) + html.escape(str(cfg["logo"]), quote=True) +
                        m.group(2) + "Logo da " + nome_attr + m.group(3),
                        pagina, count=1)
        if cfg.get("site"):
            site_attr = html.escape(str(cfg["site"]), quote=True)
            pagina = re.sub(r'(<a class="logo-link" id="logoLink" href=")[^"]*(")',
                            lambda m: m.group(1) + site_attr + m.group(2),
                            pagina, count=1)
            pagina = re.sub(r'(<a class="logo-link" id="logoLink"[^>]* aria-label=")[^"]*(")',
                            lambda m: m.group(1) + "Abrir o site oficial da " +
                            nome_attr + m.group(2), pagina, count=1)
        else:
            pagina = re.sub(r'(<a class="logo-link" id="logoLink") href="[^"]*"',
                            lambda m: m.group(1), pagina, count=1)
            pagina = re.sub(r'(<a class="logo-link" id="logoLink"[^>]* aria-label=")[^"]*(")',
                            lambda m: m.group(1) + "Logo da " + nome_attr +
                            m.group(2), pagina, count=1)
        fundo = cfg["cores"].get("fundo", "")
        if re.fullmatch(r"#[0-9a-fA-F]{6}", fundo):
            pagina = re.sub(r'(<meta name="theme-color" content=")[^"]*(")',
                            lambda m: m.group(1) + fundo + m.group(2),
                            pagina, count=1)
        novos[index] = pagina
    return novos


def aplicar(raiz, cfg, pendentes=None, progresso=None, gerar_zip=True):
    """Grava tudo; gera o zip de publicação só se gerar_zip.

    Devolve o caminho do zip, ou None no "só aplicar" (sem zip).

    Atômico na prática: prepara TODOS os conteúdos e o zip em área
    temporária antes de tocar no projeto; se algo falhar no meio da
    gravação, restaura os arquivos originais (rollback).
    pendentes: dict caminho_relativo -> Path de origem (logo/slides novos).
    """
    def passo(msg):
        if progresso:
            progresso(msg)
    raiz = Path(raiz)
    pendentes = pendentes or {}
    # Symlink NÃO escreve fora: raiz, pastas-pai (logo/icons/
    # slides e as dos alvos) e qualquer arquivo-alvo symlink
    # recusam ANTES de ler/gravar/backup/zip — nada é tocado.
    if raiz.is_symlink():
        raise ValueError(
            "A pasta do projeto é um atalho (symlink): recusei "
            "aplicar para não gravar fora dela. Abra o editor na "
            "pasta de verdade do projeto.")
    alvos = ["config.js", "index.html", "manifest.webmanifest",
             "sw.js", "og.png", "player.html", "logo", "icons", "slides",
             "icons/icon-192.png", "icons/icon-512.png",
             "icons/maskable-512.png", "icons/apple-touch-icon.png",
             "icons/favicon-64.png"]
    logo_cfg = str(cfg.get("logo", "")).strip()
    if logo_cfg and "://" not in logo_cfg:
        alvos.append(logo_cfg)
    for s_slide in cfg.get("slides", []):
        img_slide = str(s_slide.get("imagem", "")).strip()
        if img_slide and "://" not in img_slide:
            alvos.append(img_slide)
    alvos += list(pendentes) + arquivos_publicar(cfg)
    if gerar_zip:
        alvos.append(_nome_zip_seguro(cfg.get("nome", "")))
    for rel in alvos:
        if Path(rel).is_absolute() or ".." in Path(rel).parts:
            continue  # caminho inválido: o validar() barra abaixo
        comp = _componente_symlink(raiz, rel)
        if comp is not None:
            raise ValueError(
                "Recusei aplicar: '%s' é atalho (symlink) e gravar "
                "seguiria para fora da pasta do projeto. Troque o "
                "atalho pela pasta/arquivo de verdade e tente de "
                "novo; nada foi gravado."
                % comp.relative_to(raiz).as_posix())
    # Fail-closed também aqui (não só na GUI): se o config.js em
    # disco estiver fora do formato/tipos que o editor entende,
    # Aplicar e o salvar automático recusam ANTES de gravar,
    # fazer backup ou gerar zip — nada é apagado em silêncio.
    # cp1252 lê de verdade (helper único) e regrava em UTF-8,
    # com o backup preservando os bytes originais.
    config_disco = raiz / "config.js"
    if config_disco.exists():
        erro_disco = erro_config(_ler_config_arquivo(config_disco)[0])
        if erro_disco:
            raise ConfigNaoEntendido(erro_disco)
    erros = validar(cfg, raiz=raiz, pendentes=pendentes)
    if erros:
        raise ValueError("\n".join(erros))
    for rel in pendentes:
        partes = Path(rel).parts
        if Path(rel).is_absolute() or ".." in partes:
            raise ValueError("Caminho de imagem inválido: " + str(rel))

    passo("Preparando tudo (sem gravar ainda)…")
    # 1) Prepara conteúdos novos em memória — qualquer falha aqui
    #    acontece ANTES de gravar qualquer arquivo do projeto.
    textos = {raiz / "config.js": gerar_config(cfg)}
    textos.update(_preparar_manifest_e_index(raiz, cfg))
    sw = raiz / "sw.js"
    if sw.exists():
        textos[sw] = _bump_cache_texto(_decodificar_texto(
            _ler_bytes_limitado(sw, 4 * 1024 * 1024, "sw.js"),
            "sw.js")[0])
    binarios = {}
    for rel, origem in pendentes.items():
        binarios[raiz / rel] = _ler_imagem_arquivo(origem, rel)  # falha aqui = nada gravado
    # Logo nova (PNG validado): ícones do app instalado + og são
    # GERADOS dela aqui — nada de ícone velho sem aviso.
    logo_rel = str(cfg.get("logo", "")).strip()
    if logo_rel in pendentes:
        passo("Gerando ícones e imagem de compartilhamento da logo nova…")
        for rel, dados in gerar_icones_e_og(binarios[raiz / logo_rel]).items():
            binarios[raiz / rel] = dados
    nome_zip = _nome_zip_seguro(cfg["nome"]) if gerar_zip else None
    zip_path = (raiz / nome_zip) if gerar_zip else None
    overrides = {}
    for caminho, texto in textos.items():
        overrides[caminho.relative_to(raiz).as_posix()] = texto.encode("utf-8")
    for caminho, dados in binarios.items():
        overrides[caminho.relative_to(raiz).as_posix()] = dados
    zip_bytes = None
    if gerar_zip:
      with tempfile.TemporaryDirectory() as tmp:
          zip_tmp = Path(tmp) / nome_zip
          passo("Gerando o zip pronto para publicar (lista branca, sem o editor)…")
          with zipfile.ZipFile(zip_tmp, "w", zipfile.ZIP_DEFLATED) as z:
              for chave in arquivos_publicar(cfg):
                  if chave in overrides:
                      z.writestr(chave, overrides[chave])
                  else:
                      alvo = raiz / chave
                      # Symlink p/ fora ou arquivo ausente: recusa,
                      # nunca varre a pasta nem segue atalho.
                      if alvo.is_symlink() or not alvo.is_file() or \
                              raiz.resolve() not in alvo.resolve().parents:
                          raise ValueError("Arquivo de publicação ausente "
                                           "ou atalho inválido: " + chave)
                      z.write(alvo, chave)
          zip_bytes = zip_tmp.read_bytes()

    # 2) Backup do config e fotografia dos originais p/ rollback.
    passo("Fazendo backup do config.js atual…")
    config = raiz / "config.js"
    if config.exists():
        carimbo = datetime.now().strftime("%Y%m%d-%H%M%S-%f")
        destino_bak = raiz / ("config.js.bak-" + carimbo)
        n_bak = 1
        while destino_bak.exists() or destino_bak.is_symlink():
            n_bak += 1
            destino_bak = raiz / ("config.js.bak-%s-%d" % (carimbo, n_bak))
        shutil.copy2(config, destino_bak)
    tocados = list(textos) + list(binarios) + ([zip_path] if gerar_zip else [])
    originais = {c: (c.read_bytes() if c.exists() else None) for c in tocados}
    try:
        passo("Gravando imagens, manifest, título e cache…")
        for caminho, dados in binarios.items():
            _gravar_atomico(caminho, dados)
        for caminho, texto in textos.items():
            if caminho != config:
                _gravar_atomico(caminho, texto.encode("utf-8"))
        passo("Gravando config.js…")
        _gravar_atomico(config, textos[config].encode("utf-8"))
        if gerar_zip:
            passo("Gravando o zip de publicação…")
            _gravar_atomico(zip_path, zip_bytes)
    except Exception:
        # Rollback: volta cada arquivo ao estado anterior.
        for caminho, dados in originais.items():
            try:
                if dados is None:
                    if caminho.exists():
                        caminho.unlink()
                else:
                    _gravar_atomico(caminho, dados)
            except Exception:
                pass
        raise
    passo("Pronto: " + nome_zip if gerar_zip else
          "Pronto: aplicado na pasta, sem gerar zip.")
    return zip_path


# ------------------------------------------------------------------
# Salvar automaticamente (lógica pura, testável sem GUI)
# ------------------------------------------------------------------
PREVIA_AUTO_PADRAO = False  # José: prévia NÃO atualiza sozinha ao editar

def deve_atualizar_previa(auto_ao_editar, manual=False):
    """Prévia só muda no botão manual ou com a caixa ligada."""
    return bool(manual or auto_ao_editar)

# Campos numéricos da janela: aceitar o jeito que a pessoa digita
# (espaços, vírgula decimal "6,0"/"6.0", decimal real arredondado)
# SEM normalizar em silêncio — toda conversão volta com aviso
# visível; inválido devolve o texto original para o validar()
# barrar mostrando o valor digitado.
_NUM_GUI = re.compile(r"^[+-]?(?:\d+(?:[.,]\d*)?|[.,]\d+)$")

def _digitos_significativos(limpo):
    return len(re.sub(r"\D", "", limpo).lstrip("0")) or 1

def inteiro_gui(texto, rotulo, padrao_vazio=None):
    """(valor, aviso|None). Vazio usa padrao_vazio (com aviso) se
    houver; decimal converte/arredonda (com aviso); inválido ou
    gigante devolve o texto original, sem inventar/descartar
    número — o validar() barra mostrando resumo do digitado.
    Conversões menores (espaços, sinal +, zeros à esquerda)
    também voltam com aviso, nunca em silêncio."""
    if isinstance(texto, bool):
        return texto, None
    if isinstance(texto, int):
        return texto, None
    if isinstance(texto, float) and math.isfinite(texto):
        if abs(texto) > 10 ** 15:
            return texto, ("%s: número gigante %s recusado; "
                           "corrija o campo."
                           % (rotulo, resumo_digitado(texto)))
        valor = int(math.floor(texto + 0.5)) if texto >= 0 \
            else int(math.ceil(texto - 0.5))
        return valor, ("%s: %s convertido para %d."
                       % (rotulo, resumo_digitado(texto), valor)) \
            if valor != texto else None
    bruto = str(texto)
    limpo = bruto.strip()
    if not limpo:
        if padrao_vazio is not None:
            return padrao_vazio, ("%s: campo vazio, usando %d."
                                  % (rotulo, padrao_vazio))
        return texto, None
    if _NUM_GUI.match(limpo) and _digitos_significativos(limpo) > 18:
        return texto, ("%s: número gigante %s recusado; corrija "
                       "o campo." % (rotulo, resumo_digitado(bruto)))
    if re.fullmatch(r"[+-]?\d+", limpo):
        valor = int(limpo)  # <=18 dígitos: nunca estoura o limite
        aviso = ("%s: %s lido como %d."
                 % (rotulo, resumo_digitado(bruto), valor)) \
            if bruto != str(valor) else None
        return valor, aviso
    if _NUM_GUI.match(limpo):
        real = float(limpo.replace(",", "."))
        if math.isfinite(real):
            valor = int(math.floor(real + 0.5)) if real >= 0 \
                else int(math.ceil(real - 0.5))
            return valor, ("%s: %s convertido para %d."
                           % (rotulo, resumo_digitado(bruto), valor))
    return texto, None

def real_gui(texto, rotulo):
    """(valor, aviso|None) p/ coordenada/autosave: vírgula ou
    ponto, espaços; inválido/vazio/gigante devolve o original
    (nunca 0 nem descarte). Conversão menor (espaços, vírgula,
    zeros à direita) volta com aviso."""
    if isinstance(texto, bool):
        return texto, None
    if isinstance(texto, (int, float)):
        return (float(texto), None) if math.isfinite(texto) \
            else (texto, None)
    bruto = str(texto)
    limpo = bruto.strip()
    if limpo and _NUM_GUI.match(limpo):
        if _digitos_significativos(limpo) > 18:
            return texto, ("%s: número gigante %s recusado; "
                           "corrija o campo."
                           % (rotulo, resumo_digitado(bruto)))
        real = float(limpo.replace(",", "."))
        if math.isfinite(real):
            canonico = "%g" % real
            aviso = ("%s: %s lido como %s."
                     % (rotulo, resumo_digitado(bruto), canonico)) \
                if bruto != canonico else None
            return real, aviso
    return texto, None

AUTOSAVE_PADRAO_ATIVADO = False   # José: NÃO salvar sozinho
AUTOSAVE_PADRAO_SEGUNDOS = 30

def deve_autosalvar(ativado, segundos, ultima_edicao, agora, sujo, valido,
                    modal_aberto=False):
    """True só se ligado, pendente, válido, inativo e sem modal."""
    if modal_aberto or not ativado or not sujo or not valido:
        return False
    try:
        limite = float(segundos)
    except Exception:
        return False
    if limite <= 0 or ultima_edicao is None:
        return False
    return (agora - ultima_edicao) >= limite


def decisao_ao_fechar(sujo):
    """Fechar com alterações pendentes pergunta; limpo fecha direto."""
    return "perguntar" if sujo else "fechar"


# ------------------------------------------------------------------
# Servidor local de prévia com recarregamento automático
# ------------------------------------------------------------------
class Estado:
    def __init__(self, cfg):
        self.cfg = cfg
        self.versao = 0
        self.pendentes = {}  # caminho relativo -> Path (ainda não aplicado)
        self.lock = threading.Lock()

    def mudou(self):
        with self.lock:
            self.versao += 1


LIVE_RELOAD = """
<script>
(function(){var v=null;setInterval(function(){
  fetch('/__versao',{cache:'no-store'}).then(function(r){return r.text();})
  .then(function(t){if(v===null)v=t;else if(t!==v)location.reload();})
  .catch(function(){});
},700);})();
</script>
"""

TIPOS = {".html": "text/html; charset=utf-8", ".css": "text/css",
         ".js": "text/javascript; charset=utf-8",
         ".webmanifest": "application/manifest+json",
         ".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg",
         ".gif": "image/gif", ".webp": "image/webp", ".svg": "image/svg+xml",
         ".txt": "text/plain; charset=utf-8", ".ico": "image/x-icon"}


def criar_servidor(estado, raiz=ROOT, token=None):
    """Prévia só para quem abriu pelo editor: token aleatório de
    sessão (secrets) por abertura. A URL inicial leva ?t=TOKEN;
    validado, vira cookie HttpOnly SameSite=Strict. TODAS as
    rotas (/, index, config.js, __versao, arquivos) dão 403 sem
    token/cookie válido — site estranho apontando para o
    loopback NÃO lê o config.js (stream/token). Origin/Referer
    de outra origem e Sec-Fetch-Site cross-site/same-site dão
    403 mesmo com cookie. O token nunca vai para log/arquivo."""
    raiz = Path(raiz)
    token = token or secrets.token_urlsafe(32)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass  # nunca loga URL/token

        def _enviar(self, corpo, tipo="text/plain; charset=utf-8",
                    status=200, cookie=False):
            if isinstance(corpo, str):
                corpo = corpo.encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", tipo)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Referrer-Policy", "no-referrer")
            self.send_header("X-Content-Type-Options", "nosniff")
            if cookie:
                self.send_header(
                    "Set-Cookie",
                    "previa_token=%s; HttpOnly; SameSite=Strict; "
                    "Path=/" % token)
            self.send_header("Content-Length", str(len(corpo)))
            self.end_headers()
            self.wfile.write(corpo)

        def _host_ok(self):
            host = (self.headers.get("Host") or "").strip().lower()
            if host.startswith("["):
                fim = host.find("]")
                if fim < 0:
                    return False
                nome, resto = host[1:fim], host[fim+1:]
                porta = resto[1:] if resto.startswith(":") else ""
                if resto and not resto.startswith(":"):
                    return False
            else:
                nome, _sep, porta = host.partition(":")
            if nome not in ("127.0.0.1", "localhost", "::1"):
                return False
            return not porta or porta == str(self.server.server_address[1])

        def _origem_ok(self, valor):
            """Origin/Referer, se presentes, têm de ser desta prévia."""
            if not valor:
                return True
            try:
                u = urlparse(valor)
                porta = u.port
            except Exception:
                return False
            return u.scheme == "http" and \
                (u.hostname or "").lower() in \
                ("127.0.0.1", "localhost", "::1") and \
                porta == self.server.server_address[1] and \
                not u.username and not u.password

        def _autorizado(self, query):
            """(ok, veio_por_token_na_url)"""
            candidatos = parse_qs(query).get("t", [])
            for cand in candidatos:
                if hmac.compare_digest(cand, token):
                    return True, True
            for parte in (self.headers.get("Cookie") or "").split(";"):
                nome, _sep, valor = parte.strip().partition("=")
                if nome == "previa_token" and \
                        hmac.compare_digest(valor, token):
                    return True, False
            return False, False

        def do_GET(self):
            # Só loopback de verdade: Host estranho (DNS rebinding) recusa.
            if not self._host_ok():
                return self._enviar("host recusado", status=403)
            # Site estranho embutindo/buscando a prévia: 403 mesmo
            # que o navegador mande o cookie.
            fetch_site = (self.headers.get("Sec-Fetch-Site")
                          or "").strip().lower()
            if fetch_site and fetch_site not in ("same-origin", "none"):
                return self._enviar("origem recusada", status=403)
            if not self._origem_ok(self.headers.get("Origin")) or \
                    not self._origem_ok(self.headers.get("Referer")):
                return self._enviar("origem recusada", status=403)
            partes_url = urlparse(self.path)
            autorizado, por_token = self._autorizado(partes_url.query)
            if not autorizado:
                return self._enviar(
                    "prévia protegida: abra pelo editor", status=403)
            caminho = unquote(partes_url.path).lstrip("/")
            baixo = caminho.lower()
            if caminho == "__versao":
                return self._enviar(str(estado.versao),
                                    cookie=por_token)
            if caminho in ("", "__previa"):
                # Moldura de celular 360x640: o que você vê é o que
                # o ouvinte vê (corte/altura reais, não janela do PC).
                moldura = ("<!DOCTYPE html><html><head><meta charset='utf-8'>"
                  "<title>Prévia — celular 360x640</title><style>"
                  "body{margin:0;background:#222;display:grid;place-items:center;"
                  "min-height:100vh;font-family:sans-serif;color:#fff}"
                  ".fone{width:360px;height:640px;border:10px solid #000;"
                  "border-radius:36px;overflow:hidden;background:#000}"
                  "iframe{width:100%;height:100%;border:0}"
                  "p{text-align:center;margin:8px}</style></head><body><div>"
                  "<p>Prévia em celular 360×640 — prévia NÃO é salvamento</p>"
                  "<div class='fone'><iframe src='/index.html'></iframe></div>"
                  "</div></body></html>")
                return self._enviar(moldura, TIPOS[".html"],
                                    cookie=por_token)
            if baixo == "index.html":
                alvo_index = raiz / "index.html"
                if _componente_symlink(raiz, "index.html") is not None \
                        or not alvo_index.is_file():
                    return self._enviar("não encontrado", status=404,
                                        cookie=por_token)
                try:
                    pagina = _decodificar_texto(
                        _ler_bytes_limitado(alvo_index,
                                            4 * 1024 * 1024,
                                            "index.html"),
                        "index.html")[0]
                except ValueError as exc:
                    return self._enviar(str(exc), status=400,
                                        cookie=por_token)
                pagina = pagina.replace("</body>",
                                        LIVE_RELOAD + "</body>")
                return self._enviar(pagina, TIPOS[".html"],
                                    cookie=por_token)
            if baixo == "config.js":
                with estado.lock:
                    cfg_previa = estado.cfg
                try:
                    texto = gerar_config(cfg_previa)
                except (ValueError, KeyError) as exc:
                    return self._enviar(
                        "// prévia: confira o editor — %s\n" % exc,
                        TIPOS[".js"], status=400, cookie=por_token)
                return self._enviar(texto, TIPOS[".js"],
                                    cookie=por_token)
            if baixo == "sw.js":
                return self._enviar("// prévia local: sem service worker\n",
                                    TIPOS[".js"], cookie=por_token)
            with estado.lock:
                pendente = estado.pendentes.get(caminho)
            if pendente and Path(pendente).exists():
                tipo = TIPOS.get(Path(caminho).suffix.lower(),
                                 "application/octet-stream")
                try:
                    dados = _ler_imagem_arquivo(pendente, caminho)
                except (ValueError, OSError):
                    return self._enviar("não encontrado", status=404,
                                        cookie=por_token)
                return self._enviar(dados, tipo, cookie=por_token)
            # LISTA BRANCA: só arquivos do app. Backup do config,
            # .env, notas, editor e qualquer outro arquivo: 404.
            permitidos = set(arquivos_publicar(estado.cfg)) | {
                "logo/logo.png", "slides/exemplo-anuncie.png",
                "slides/exemplo-programacao.png"}
            if caminho not in permitidos:
                return self._enviar("não encontrado", status=404,
                                    cookie=por_token)
            alvo = raiz / caminho
            # Pasta/arquivo symlink p/ fora da raiz: não serve.
            if _componente_symlink(raiz, caminho) is not None or \
                    not alvo.is_file() or \
                    raiz.resolve() not in alvo.resolve().parents:
                return self._enviar("não encontrado", status=404,
                                    cookie=por_token)
            tipo = TIPOS.get(alvo.suffix.lower(), "application/octet-stream")
            try:
                dados = _ler_bytes_limitado(alvo, 8 * 1024 * 1024,
                                            caminho)
            except (ValueError, OSError):
                return self._enviar("não encontrado", status=404,
                                    cookie=por_token)
            return self._enviar(dados, tipo, cookie=por_token)

    servidor = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    servidor.token_previa = token
    servidor.url_previa = "http://127.0.0.1:%d/?t=%s" % (
        servidor.server_address[1], token)
    threading.Thread(target=servidor.serve_forever, daemon=True).start()
    return servidor


# ------------------------------------------------------------------
# Janela de edição (Tkinter)
# ------------------------------------------------------------------
def main():
    try:
        import tkinter as tk
        from tkinter import colorchooser, filedialog, messagebox, ttk
    except Exception as exc:  # pragma: no cover
        msg = ("O editor precisa do Python com Tkinter (janela). "
               "Reinstale o Python marcando tcl/tk. Detalhe: %s" % exc)
        print(msg)
        try:
            (ROOT / "ERRO_EDITOR.txt").write_text(msg, encoding="utf-8")
        except Exception:
            pass
        return 1
    if not CONFIG_PATH.exists():
        msg = ("config.js não encontrado ao lado do editor. O "
               "Editar_App.pyw precisa ficar na RAIZ do projeto, "
               "junto do config.js.")
        print(msg)
        try:
            oculto = tk.Tk(); oculto.withdraw()
            messagebox.showerror("Editor", msg); oculto.destroy()
        except Exception:
            pass
        return 1

    def ler_config():
        # Helper único: UTF-8 ou cp1252 (Bloco de Notas antigo);
        # ao aplicar, regrava em UTF-8 com backup dos originais.
        # Byte inválido nos dois levanta ValueError claro.
        return _ler_config_arquivo(CONFIG_PATH)
    try:
        fonte_config, era_cp1252 = ler_config()
    except (ValueError, OSError) as exc:
        print("Editor não abriu:", exc)
        try:
            oculto = tk.Tk(); oculto.withdraw()
            messagebox.showerror(
                "config.js ilegível",
                str(exc) + "\n\nO editor não abriu e nada foi gravado.")
            oculto.destroy()
        except Exception:
            pass
        return 1
    try:
        cfg = parse_config(fonte_config)
    except ConfigNaoEntendido as exc:
        # Fail-closed: avisa e não abre — Aplicar/autosave recusados
        # até o config.js ser corrigido. Nada gravado.
        print("Editor não abriu:", exc)
        try:
            oculto = tk.Tk()
            oculto.withdraw()
            messagebox.showerror(
                "config.js não entendido",
                str(exc) + "\n\nO editor não abriu e nada foi gravado. "
                "Corrija o config.js (ou restaure um backup) e abra de novo.")
            oculto.destroy()
        except Exception:
            pass
        return 1
    estado = Estado(cfg)
    aviso_cp1252 = era_cp1252
    servidor = criar_servidor(estado)
    # URL inicial com token de sessão: só quem abre pelo editor
    # entra na prévia (cookie HttpOnly depois). Nunca em log.
    url_previa = servidor.url_previa

    root = tk.Tk()
    root.title("Editar o app da rádio — editar não grava nada")
    # Janela pela escala do sistema (100% = tk scaling 1,333),
    # sem passar da tela: em 150/200% a janela nasce maior e o
    # mínimo acompanha, em vez de espremer botões e campos.
    try:
        escala = float(root.tk.call("tk", "scaling")) / 1.3333333
    except Exception:
        escala = 1.0
    escala = max(1.0, min(escala, 2.5))
    tela_w = max(480, root.winfo_screenwidth() - 40)
    tela_h = max(420, root.winfo_screenheight() - 80)
    largura = min(max(640, int(760 * escala)), tela_w)
    altura = min(max(520, int(680 * escala)), tela_h)
    root.geometry("%dx%d" % (largura, altura))
    root.minsize(min(int(640 * escala), largura),
                 min(int(520 * escala), altura))

    status = tk.StringVar(value="Editar NÃO grava nada e a prévia NÃO atualiza "
                                "sozinha. Use 'Atualizar prévia' para ver; "
                                "só APLICAR grava na pasta.")
    vars_texto = {}
    vars_bool = {}
    vars_cor = {}
    vars_textos_tela = {}
    vars_tamanhos = {}
    slides_estado = [dict(s) for s in cfg["slides"]]
    avisos_coleta = []   # conversões numéricas da última coleta
    avisos_slide = {}    # índice -> aviso (ex.: segundos vazio)
    # NÃO salva automaticamente (pedido do José): prévia não grava;
    # autosave vem DESLIGADO e só grava se ele ligar a opção.
    cfg_gravado = [dict(cfg)]
    ultima_edicao = [None]
    suprimir_edicao = [False]
    indicador = tk.StringVar(value="✓ Tudo aplicado/gravado")
    var_autosave = tk.BooleanVar(value=AUTOSAVE_PADRAO_ATIVADO)
    var_autosave_seg = tk.StringVar(value=str(AUTOSAVE_PADRAO_SEGUNDOS))
    var_previa_auto = tk.BooleanVar(value=PREVIA_AUTO_PADRAO)

    def _autosave_ligado(*_):
        # Ligar a opção zera a contagem: inatividade ANTERIOR a ligar
        # não conta (senão salvaria na hora, sem ele esperar nada).
        if var_autosave.get():
            ultima_edicao[0] = time.monotonic()
    var_autosave.trace_add("write", _autosave_ligado)

    def coletar():
        avisos_coleta.clear()
        novo = dict(estado.cfg)
        for campo, var in vars_texto.items():
            novo[campo] = var.get()  # sem strip: espaço é do usuário
        for campo, var in vars_bool.items():
            novo[campo] = bool(var.get())
        novo["cores"] = {c: vars_cor[c].get() for c in CORES}
        valor, aviso = inteiro_gui(var_volume.get(),
                                   "Volume ao abrir", padrao_vazio=80)
        novo["volumeInicial"] = valor
        if aviso:
            avisos_coleta.append(aviso)
        for campo, var, rotulo in (("latitude", var_lat, "Latitude"),
                                   ("longitude", var_lon, "Longitude")):
            valor, aviso = real_gui(var.get(), rotulo)
            novo[campo] = valor  # inválido: validar barra (não vira 0)
            if aviso:
                avisos_coleta.append(aviso)
        novo["textos"] = {chave: vars_textos_tela[chave].get()
                          for chave, _r, _p, _t in TEXTOS_TELA}
        novo["tamanhos"] = {}
        for chave, rotulo_t, padrao, minimo, maximo in TAMANHOS_TELA:
            valor, aviso = inteiro_gui(vars_tamanhos[chave].get(),
                                       "Tamanho " + rotulo_t,
                                       padrao_vazio=padrao)
            if aviso:
                avisos_coleta.append(aviso)
            # Sem cortar para a faixa em silêncio: fora da faixa
            # o validar() barra Aplicar/autosave até corrigir.
            novo["tamanhos"][chave] = valor
        novo["slides"] = [dict(s) for s in slides_estado]
        for i in range(len(slides_estado)):
            if i in avisos_slide:
                avisos_coleta.append("Slide %d %s" % (i + 1, avisos_slide[i]))
        return novo

    def esta_sujo():
        with estado.lock:
            pendentes = bool(estado.pendentes)
        try:
            return pendentes or coletar() != cfg_gravado[0]
        except Exception:
            return True

    def atualizar_indicador():
        indicador.set("● Alterações não aplicadas" if esta_sujo()
                      else "✓ Tudo aplicado/gravado")

    pendente_timer = [None]
    def atualizar_previa_agora():
        """Só memória: manda o editado ao servidor local da prévia.
        NENHUM arquivo da pasta é gravado aqui."""
        with estado.lock:
            estado.cfg = coletar()
        estado.mudou()
        atualizar_indicador()
        status.set("Prévia atualizada — isto NÃO é salvamento: "
                   "nenhum arquivo foi gravado. Só APLICAR grava."
                   + ((" Avisos: " + " ".join(avisos_coleta))
                      if avisos_coleta else ""))
    def agendar_previa(*_):
        if not suprimir_edicao[0]:
            ultima_edicao[0] = time.monotonic()
        atualizar_indicador()
        if pendente_timer[0]:
            root.after_cancel(pendente_timer[0]); pendente_timer[0] = None
        if not deve_atualizar_previa(var_previa_auto.get()):
            if not suprimir_edicao[0]:
                status.set("Editado (só na memória): nada gravado e a "
                           "prévia não mudou. Clique em 'Atualizar "
                           "prévia' para ver; só APLICAR grava.")
            return
        pendente_timer[0] = root.after(350, atualizar_previa_agora)

    # RODAPÉ PRIMEIRO, empacotado embaixo ANTES das abas: assim
    # indicador, autosave, prévia, status e os botões de ação
    # NUNCA saem da janela — quem encolhe/rola é a aba, não o
    # rodapé. (Antes as abas consumiam a janela mínima/escala
    # ampliada e SÓ APLICAR/APLICAR/DESCARTAR sumiam.)
    rodape = ttk.Frame(root, padding=(10, 4, 10, 8))
    rodape.pack(side="bottom", fill="x")
    rodape.columnconfigure(0, weight=1)
    linha_save = ttk.Frame(rodape)
    linha_save.grid(row=0, column=0, sticky="ew")
    rotulo_indicador = ttk.Label(linha_save, textvariable=indicador,
                                 font=("", 10, "bold"))
    rotulo_indicador.grid(row=0, column=0, sticky="w")
    grupo_auto = ttk.Frame(linha_save)
    grupo_auto.grid(row=0, column=1, sticky="e", padx=(18, 0))
    linha_save.columnconfigure(1, weight=1)
    check_auto = ttk.Checkbutton(
        grupo_auto, text="Salvar automaticamente após inatividade",
        variable=var_autosave)
    check_auto.grid(row=0, column=0, sticky="w", padx=(0, 4))
    spin_auto = ttk.Spinbox(grupo_auto, from_=5, to=600, width=5,
                            textvariable=var_autosave_seg)
    spin_auto.grid(row=0, column=1, sticky="w")
    label_auto = ttk.Label(grupo_auto,
                           text="segundos (desligado por padrão)")
    label_auto.grid(row=0, column=2, sticky="w", padx=4)
    linha_previa = ttk.Frame(rodape)
    linha_previa.grid(row=1, column=0, sticky="ew", pady=(2, 0))
    check_previa = ttk.Checkbutton(
        linha_previa,
        text="Atualizar prévia ao editar (desligado por padrão)",
        variable=var_previa_auto)
    check_previa.grid(row=0, column=0, sticky="w")
    botao_previa = ttk.Button(linha_previa, text="Atualizar prévia",
                              command=atualizar_previa_agora)
    botao_previa.grid(row=0, column=1, sticky="w", padx=8)
    nota_previa = ttk.Label(
        linha_previa,
        text="Prévia não é salvamento — nada gravado até APLICAR.")
    nota_previa.grid(row=0, column=2, sticky="w")
    def _previa_auto_mudou(*_):
        if var_previa_auto.get():
            atualizar_previa_agora()
        else:
            status.set("Prévia automática desligada. A prévia continua "
                       "mostrando o editado até você clicar em "
                       "'Atualizar prévia' ou DESCARTAR. Nada gravado.")
    var_previa_auto.trace_add("write", _previa_auto_mudou)
    rotulo_status = ttk.Label(rodape, textvariable=status,
                              wraplength=720)
    rotulo_status.grid(row=2, column=0, sticky="ew", pady=(2, 4))
    barra = ttk.Frame(rodape)
    barra.grid(row=3, column=0, sticky="ew")

    # Janela estreita/escala grande: as linhas do rodapé quebram
    # em duas em vez de cortar texto ou empurrar botão para fora.
    _rodape_estado = [None]
    _nota_pedido = [nota_previa.winfo_reqwidth()]
    def _ajustar_rodape(evento=None):
        largura = rodape.winfo_width()
        if largura <= 1:
            return
        rotulo_status.configure(wraplength=max(200, largura - 24))
        nota_previa.configure(wraplength=max(200, largura - 24))
        # Larguras pedidas dos pedaços (constantes): a decisão só
        # depende da largura da janela, sem oscilar ao regradejar.
        auto_inteiro = (check_auto.winfo_reqwidth()
                        + spin_auto.winfo_reqwidth()
                        + label_auto.winfo_reqwidth() + 12)
        auto_quebrado = max(check_auto.winfo_reqwidth(),
                            spin_auto.winfo_reqwidth()
                            + label_auto.winfo_reqwidth() + 8)
        quebra_auto = largura < auto_inteiro + 24
        grupo_largura = auto_quebrado if quebra_auto else auto_inteiro
        quebra_save = largura < (rotulo_indicador.winfo_reqwidth()
                                 + grupo_largura + 40)
        quebra_previa = largura < (check_previa.winfo_reqwidth()
                                   + botao_previa.winfo_reqwidth() + 32)
        quebra_nota = largura < (check_previa.winfo_reqwidth()
                                 + botao_previa.winfo_reqwidth()
                                 + _nota_pedido[0] + 40)
        estado = (quebra_auto, quebra_save, quebra_previa, quebra_nota)
        if estado == _rodape_estado[0]:
            return
        _rodape_estado[0] = estado
        if quebra_auto:
            check_auto.grid(row=0, column=0, columnspan=3, sticky="w",
                            padx=0)
            spin_auto.grid(row=1, column=0, sticky="w")
            label_auto.grid(row=1, column=1, columnspan=2, sticky="w",
                            padx=4)
        else:
            check_auto.grid(row=0, column=0, columnspan=1, sticky="w",
                            padx=(0, 4))
            spin_auto.grid(row=0, column=1, sticky="w")
            label_auto.grid(row=0, column=2, columnspan=1, sticky="w",
                            padx=4)
        if quebra_save:
            grupo_auto.grid(row=1, column=0, sticky="w", padx=0)
        else:
            grupo_auto.grid(row=0, column=1, sticky="e", padx=(18, 0))
        if quebra_previa:
            botao_previa.grid(row=1, column=0, sticky="w", padx=0)
            nota_previa.grid(row=2, column=0, columnspan=3, sticky="w")
        elif quebra_nota:
            botao_previa.grid(row=0, column=1, sticky="w", padx=8)
            nota_previa.grid(row=1, column=0, columnspan=3, sticky="w")
        else:
            botao_previa.grid(row=0, column=1, sticky="w", padx=8)
            nota_previa.grid(row=0, column=2, columnspan=1, sticky="w")
    rodape.bind("<Configure>", _ajustar_rodape)

    abas = ttk.Notebook(root)
    abas.pack(fill="both", expand=True, padx=8, pady=(8, 4))

    def _rolagem_mouse(canvas):
        def roda(evento):
            if getattr(evento, "delta", 0):
                canvas.yview_scroll(
                    -1 if evento.delta > 0 else 1, "units")
            elif getattr(evento, "num", 0) == 4:
                canvas.yview_scroll(-1, "units")
            elif getattr(evento, "num", 0) == 5:
                canvas.yview_scroll(1, "units")
        canvas.bind("<Enter>", lambda _e: (
            canvas.bind_all("<MouseWheel>", roda),
            canvas.bind_all("<Button-4>", roda),
            canvas.bind_all("<Button-5>", roda)))
        canvas.bind("<Leave>", lambda _e: (
            canvas.unbind_all("<MouseWheel>"),
            canvas.unbind_all("<Button-4>"),
            canvas.unbind_all("<Button-5>")))

    def aba(nome, rolavel=True):
        # Cada aba rola por conta própria (vertical e horizontal):
        # campo nenhum fica cortado/inacessível em janela mínima
        # ou escala ampliada — rola-se até ele.
        frame = ttk.Frame(abas)
        abas.add(frame, text=nome)
        if not rolavel:
            inner = ttk.Frame(frame, padding=12)
            inner.pack(fill="both", expand=True)
            inner.columnconfigure(1, weight=1)
            return inner
        canvas = tk.Canvas(frame, highlightthickness=0)
        vscroll = ttk.Scrollbar(frame, orient="vertical",
                                command=canvas.yview)
        hscroll = ttk.Scrollbar(frame, orient="horizontal",
                                command=canvas.xview)
        inner = ttk.Frame(canvas, padding=12)
        inner.columnconfigure(1, weight=1)
        janela = canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=vscroll.set,
                         xscrollcommand=hscroll.set)
        canvas.grid(row=0, column=0, sticky="nsew")
        vscroll.grid(row=0, column=1, sticky="ns")
        hscroll.grid(row=1, column=0, sticky="ew")
        frame.rowconfigure(0, weight=1)
        frame.columnconfigure(0, weight=1)
        largura_aplicada = [0]
        def ajustar(_evento=None):
            # Largura do conteúdo: a maior entre a pedida e a do
            # canvas (campos esticam quando há espaço; quando não
            # há, a rolagem horizontal alcança o resto).
            largura = max(inner.winfo_reqwidth(), canvas.winfo_width())
            if largura != largura_aplicada[0]:
                largura_aplicada[0] = largura
                canvas.itemconfigure(janela, width=largura)
            canvas.configure(scrollregion=canvas.bbox("all"))
        inner.bind("<Configure>", ajustar)
        canvas.bind("<Configure>", ajustar)
        _rolagem_mouse(canvas)
        return inner

    def campo(frame, linha, rotulo, chave, dica=""):
        ttk.Label(frame, text=rotulo).grid(row=linha, column=0, sticky="w", pady=3)
        var = tk.StringVar(value=str(cfg.get(chave, "")))
        var.trace_add("write", agendar_previa)
        vars_texto[chave] = var
        ttk.Entry(frame, textvariable=var).grid(
            row=linha, column=1, sticky="ew", pady=3, padx=(8, 0))
        if dica:
            ttk.Label(frame, text=dica, foreground="#666").grid(
                row=linha, column=2, sticky="w", padx=(8, 0))
        return var

    # Aba Rádio
    f = aba("Rádio")
    campo(f, 0, "Nome da rádio", "nome")
    campo(f, 1, "Slogan", "slogan")
    campo(f, 2, "Cidade", "cidade", "ex.: Escada-PE")
    campo(f, 3, "Site oficial (logo clicável)", "site", "https://…")
    campo(f, 4, "Streaming (link do áudio)", "streamUrl", "https://…")
    campo(f, 5, "Música em execução (opcional)", "musicaAtualUrl",
          "vazio = procura sozinho")
    ttk.Label(f, text="Logo").grid(row=6, column=0, sticky="w", pady=3)
    var_logo = tk.StringVar(value=cfg["logo"])
    vars_texto["logo"] = var_logo
    ttk.Entry(f, textvariable=var_logo, state="readonly").grid(
        row=6, column=1, sticky="ew", pady=3, padx=(8, 0))

    def trocar_logo():
        caminho = filedialog.askopenfilename(
            title="Escolher a logo (PNG — ícones e og são gerados dela)",
            filetypes=[("Logo PNG", "*.png")])
        if not caminho:
            return
        try:
            dados = _ler_imagem_arquivo(caminho, "Logo")
        except (ValueError, OSError) as exc:
            messagebox.showerror("Logo recusada", str(exc))
            return
        erros_img = validar_imagem_bytes(
            dados, "Logo", formatos=("png",),
            max_lado=LOGO_MAX_LADO, max_pixels=LOGO_MAX_PIXELS,
            extensao=Path(caminho).suffix.lower())
        if erros_img:
            messagebox.showerror("Logo recusada", "\n".join(erros_img))
            return
        rel = "logo/logo.png"
        with estado.lock:
            estado.pendentes[rel] = Path(caminho)
        var_logo.set(rel)
        agendar_previa()
        status.set("Logo PNG escolhida (só na memória). Ao APLICAR, ícones do app e imagem de compartilhamento são gerados dela.")
    ttk.Button(f, text="Trocar logo…", command=trocar_logo).grid(
        row=6, column=2, padx=(8, 0))

    ttk.Label(f, text="Volume ao abrir (0–100)").grid(row=7, column=0, sticky="w", pady=3)
    var_volume = tk.StringVar(value=str(cfg["volumeInicial"]))
    var_volume.trace_add("write", agendar_previa)
    ttk.Spinbox(f, from_=0, to=100, textvariable=var_volume, width=8).grid(
        row=7, column=1, sticky="w", pady=3, padx=(8, 0))

    def caixa(frame, linha, rotulo, chave, dica=""):
        var = tk.BooleanVar(value=bool(cfg.get(chave)))
        var.trace_add("write", agendar_previa)
        vars_bool[chave] = var
        ttk.Checkbutton(frame, text=rotulo, variable=var).grid(
            row=linha, column=0, columnspan=2, sticky="w", pady=3)
        if dica:
            ttk.Label(frame, text=dica, foreground="#666").grid(
                row=linha, column=2, sticky="w", padx=(8, 0))
        return var

    caixa(f, 8, "Autoplay: tocar sozinho ao abrir o app", "autoplay",
          "o navegador pode exigir um toque")
    caixa(f, 9, "Mostrar hora certa e calendário", "mostrarRelogio")
    caixa(f, 10, "Mostrar temperatura da cidade", "mostrarTemperatura")
    ttk.Label(f, text="Latitude / Longitude").grid(row=11, column=0, sticky="w", pady=3)
    var_lat = tk.StringVar(value=str(cfg["latitude"]))
    var_lon = tk.StringVar(value=str(cfg["longitude"]))
    var_lat.trace_add("write", agendar_previa)
    var_lon.trace_add("write", agendar_previa)
    linha_ll = ttk.Frame(f)
    linha_ll.grid(row=11, column=1, sticky="w", padx=(8, 0))
    ttk.Entry(linha_ll, textvariable=var_lat, width=14).pack(side="left")
    ttk.Entry(linha_ll, textvariable=var_lon, width=14).pack(side="left", padx=6)
    ttk.Label(f, text="Posição dos slides").grid(row=12, column=0, sticky="w", pady=3)
    var_pos = tk.StringVar(value=cfg["posicaoSlides"])
    var_pos.trace_add("write", agendar_previa)
    vars_texto["posicaoSlides"] = var_pos
    ttk.Combobox(f, textvariable=var_pos, values=["acima", "abaixo"],
                 state="readonly", width=12).grid(
                     row=12, column=1, sticky="w", pady=3, padx=(8, 0))

    # Aba Redes
    f = aba("WhatsApp e redes")
    campo(f, 0, "WhatsApp (DDI+DDD+número)", "whatsapp", "só números")
    campo(f, 1, "Instagram", "instagram", "https://…")
    campo(f, 2, "Facebook", "facebook", "https://…")
    campo(f, 3, "YouTube", "youtube", "https://…")
    campo(f, 4, "TikTok", "tiktok", "https://…")
    ttk.Label(f, text="Campo vazio = ícone escondido na página.",
              foreground="#666").grid(row=5, column=0, columnspan=3, sticky="w", pady=8)

    # Aba Cores
    f = aba("Cores")
    amostras = {}
    for i, cor in enumerate(CORES):
        ttk.Label(f, text=ROTULOS_COR[cor]).grid(row=i, column=0, sticky="w", pady=4)
        var = tk.StringVar(value=cfg["cores"].get(
            cor, "" if cor == "cartao" else "#000000"))
        var.trace_add("write", agendar_previa)
        vars_cor[cor] = var
        ttk.Entry(f, textvariable=var, width=12).grid(
            row=i, column=1, sticky="w", pady=4, padx=(8, 0))
        amostra = tk.Label(f, text="   ", relief="solid", borderwidth=1,
                           background=var.get() if re.fullmatch(
                               r"#[0-9a-fA-F]{6}", var.get()) else "#000000")
        amostra.grid(row=i, column=2, padx=8)
        amostras[cor] = amostra

        def escolher(c=cor, v=var, a=amostra):
            atual = v.get() if re.fullmatch(r"#[0-9a-fA-F]{6}", v.get()) else "#000000"
            _rgb, hexcor = colorchooser.askcolor(color=atual, title=ROTULOS_COR[c])
            if hexcor:
                v.set(hexcor.lower())
                a.configure(background=hexcor)
        ttk.Button(f, text="Escolher…", command=escolher).grid(row=i, column=3)
        var.trace_add("write", lambda *_a, v=var, a=amostra: a.configure(
            background=v.get()) if re.fullmatch(r"#[0-9a-fA-F]{6}", v.get()) else None)

        if cor == "cartao":
            def pintar_auto(*_a, v=var, a=amostra):
                if v.get() == "":  # automático: amostra neutra, não preta
                    a.configure(background="#d9d9d9")
            var.trace_add("write", pintar_auto)
            pintar_auto()
            ttk.Button(f, text="Automático",
                       command=lambda v=var: v.set("")).grid(
                           row=i, column=4, padx=(6, 0))


    # Aba Tela/Textos: TODOS os textos visíveis + tamanhos, com rolagem
    f = aba("Tela/Textos", rolavel=False)  # já tem rolagem própria
    tela_canvas = tk.Canvas(f, highlightthickness=0)
    tela_scroll = ttk.Scrollbar(f, orient="vertical", command=tela_canvas.yview)
    tela_inner = ttk.Frame(tela_canvas)
    tela_inner.columnconfigure(1, weight=1)
    tela_janela = tela_canvas.create_window((0, 0), window=tela_inner,
                                            anchor="nw")
    tela_canvas.configure(yscrollcommand=tela_scroll.set)
    tela_inner.bind("<Configure>", lambda _e: tela_canvas.configure(
        scrollregion=tela_canvas.bbox("all")))
    # Conteúdo acompanha a largura do canvas: campo nenhum cortado.
    tela_canvas.bind("<Configure>", lambda e: tela_canvas.itemconfigure(
        tela_janela, width=e.width))
    _rolagem_mouse(tela_canvas)
    tela_canvas.pack(side="left", fill="both", expand=True)
    tela_scroll.pack(side="right", fill="y")
    ttk.Label(tela_inner, text="Textos da tela — {nome}, {slogan} e {minutos} "
              "são trocados sozinhos ao atualizar a prévia.",
              foreground="#666").grid(row=0, column=0, columnspan=2,
                                      sticky="w", pady=(0, 6))
    linha = 1
    for chave, rotulo, padrao, _teto in TEXTOS_TELA:
        ttk.Label(tela_inner, text=rotulo).grid(row=linha, column=0,
                                                sticky="w", pady=2)
        var = tk.StringVar(value=cfg.get("textos", {}).get(chave, padrao))
        var.trace_add("write", agendar_previa)
        vars_textos_tela[chave] = var
        ttk.Entry(tela_inner, textvariable=var).grid(
            row=linha, column=1, sticky="ew", pady=2, padx=(8, 0))
        linha += 1
    ttk.Label(tela_inner, text="Tamanhos da tela",
              font=("", 11, "bold")).grid(row=linha, column=0, columnspan=2,
                                           sticky="w", pady=(12, 4))
    linha += 1
    for chave, rotulo, padrao, minimo, maximo in TAMANHOS_TELA:
        ttk.Label(tela_inner, text=rotulo).grid(row=linha, column=0,
                                                sticky="w", pady=2)
        var = tk.StringVar(value=str(cfg.get("tamanhos", {}).get(chave, padrao)))
        var.trace_add("write", agendar_previa)
        vars_tamanhos[chave] = var
        ttk.Spinbox(tela_inner, from_=minimo, to=maximo, textvariable=var,
                    width=8).grid(row=linha, column=1, sticky="w",
                                  pady=2, padx=(8, 0))
        linha += 1

    # Aba Slides: ações NO TOPO, sempre visíveis sem rolar —
    # botão pequeno embaixo dos campos passava despercebido.
    f = aba("Slides / comerciais")
    f.columnconfigure(0, weight=1)
    botoes = ttk.Frame(f)
    botoes.grid(row=0, column=0, columnspan=4, sticky="ew", pady=(0, 8))
    lista = tk.Listbox(f, height=5, exportselection=False)
    # exportselection=False: selecionar texto no Título NÃO pode
    # apagar a seleção da lista (senão editar/remover/mover o
    # comercial novo para de funcionar em silêncio).
    lista.grid(row=1, column=0, columnspan=4, sticky="nsew")
    f.rowconfigure(1, weight=1)

    def rotulo_slide(s):
        return (s["titulo"] or s["imagem"] or "(slide vazio)") + \
               "  [%ss]" % (s["segundos"],)

    carregando_slide = [False]
    def refrescar_lista(manter=None):
        lista.delete(0, "end")
        for s in slides_estado:
            lista.insert("end", rotulo_slide(s))
        if manter is not None and slides_estado:
            manter = min(manter, len(slides_estado) - 1)
            lista.selection_set(manter)
            lista.see(manter)  # novo/selecionado sempre à vista
            carregar_slide()
        elif not slides_estado:
            # Sem slide: campos limpos (nada de dado velho na tela).
            carregando_slide[0] = True
            try:
                for var in campos_slide.values():
                    var.set("")
            finally:
                carregando_slide[0] = False

    campos_slide = {}
    entradas_slide = {}
    for i, (chave, rotulo) in enumerate(
            [("imagem", "Imagem (pasta slides/)"), ("titulo", "Título"),
             ("texto", "Texto"), ("link", "Link do anunciante (https)"),
             ("segundos", "Segundos na tela (3–30)")]):
        ttk.Label(f, text=rotulo).grid(row=2 + i, column=0, sticky="w", pady=2)
        var = tk.StringVar()
        campos_slide[chave] = var
        if chave == "segundos":
            entrada = ttk.Spinbox(f, from_=3, to=30, textvariable=var,
                                  width=8)
            entrada.grid(row=2 + i, column=1, sticky="w",
                         pady=2, padx=(8, 0))
        else:
            entrada = ttk.Entry(f, textvariable=var)
            entrada.grid(row=2 + i, column=1, columnspan=3, sticky="ew",
                         pady=2, padx=(8, 0))
        entradas_slide[chave] = entrada

    def indice():
        sel = lista.curselection()
        return sel[0] if sel else None

    def carregar_slide(*_):
        i = indice()
        if i is None:
            return
        # Sem isto, cada var.set dispara gravar_slide com os outros
        # campos ainda vazios/do slide anterior e APAGA título,
        # texto e segundos do slide (bug da captura do José).
        valores = dict(slides_estado[i])
        carregando_slide[0] = True
        try:
            for chave, var in campos_slide.items():
                var.set(str(valores[chave]))
        finally:
            carregando_slide[0] = False

    def gravar_slide(*_):
        if carregando_slide[0]:
            return
        i = indice()
        if i is None:
            return
        s = slides_estado[i]
        for chave in ("imagem", "titulo", "texto", "link"):
            s[chave] = campos_slide[chave].get()
        valor, aviso = inteiro_gui(campos_slide["segundos"].get(),
                                   "segundos", padrao_vazio=6)
        s["segundos"] = valor  # inválido: validar barra mostrando
        if aviso:
            avisos_slide[i] = aviso
        else:
            avisos_slide.pop(i, None)
        lista.delete(i)
        lista.insert(i, rotulo_slide(s))
        lista.selection_set(i)
        agendar_previa()
        if aviso:
            status.set("Slide %d %s Nada gravado até APLICAR." % (i + 1, aviso))

    for var in campos_slide.values():
        var.trace_add("write", gravar_slide)
    lista.bind("<<ListboxSelect>>", carregar_slide)

    def adicionar():
        if len(slides_estado) >= 30:
            messagebox.showinfo(
                "Slides", "Máximo de 30 comerciais. Remova um "
                "antes de adicionar outro.")
            status.set("Máximo de 30 comerciais — nada foi adicionado.")
            return
        # Avisos dos slides existentes ficam (índices não mudam).
        slides_estado.append({"imagem": "", "titulo": "Novo comercial",
                              "texto": "", "link": "", "segundos": 6})
        refrescar_lista(len(slides_estado) - 1)
        agendar_previa()
        entradas_slide["titulo"].focus_set()
        entradas_slide["titulo"].selection_range(0, "end")
        status.set("Novo comercial %d adicionado e selecionado "
                   "(só na memória). Preencha título/foto e clique "
                   "em SÓ APLICAR para gravar." % len(slides_estado))

    def remover():
        nonlocal avisos_slide
        i = indice()
        if i is None:
            messagebox.showinfo("Slides", "Selecione um comercial primeiro.")
            return
        if i is not None:
            # Só o aviso do removido sai; os demais acompanham
            # o slide (índice novo, número regenerado na coleta).
            avisos_slide = {k if k < i else k - 1: v
                            for k, v in avisos_slide.items() if k != i}
            slides_estado.pop(i)
            refrescar_lista(i)
            agendar_previa()

    def mover(delta):
        i = indice()
        if i is None:
            messagebox.showinfo("Slides", "Selecione um comercial primeiro.")
            return
        j = i + delta
        if 0 <= j < len(slides_estado):
            # Avisos trocam junto com os slides, sem sumir.
            if i in avisos_slide or j in avisos_slide:
                ai = avisos_slide.pop(i, None)
                aj = avisos_slide.pop(j, None)
                if aj is not None:
                    avisos_slide[i] = aj
                if ai is not None:
                    avisos_slide[j] = ai
            slides_estado[i], slides_estado[j] = slides_estado[j], slides_estado[i]
            refrescar_lista(j)
            agendar_previa()

    def foto_slide():
        i = indice()
        if i is None:
            messagebox.showinfo("Slides", "Selecione um slide primeiro.")
            return
        caminho = filedialog.askopenfilename(
            title="Foto do comercial (ideal 1200x628)",
            filetypes=[("Imagens", "*.png *.jpg *.jpeg *.webp")])
        if not caminho:
            return
        try:
            dados = _ler_imagem_arquivo(caminho, "Foto do slide")
        except (ValueError, OSError) as exc:
            messagebox.showerror("Foto recusada", str(exc))
            return
        erros_img = validar_imagem_bytes(
            dados, "Foto do slide", max_lado=SLIDE_MAX_LADO,
            max_pixels=SLIDE_MAX_PIXELS,
            extensao=Path(caminho).suffix.lower())
        if erros_img:
            messagebox.showerror("Foto recusada", "\n".join(erros_img))
            return
        info = info_imagem(dados)
        aviso = ""
        if info and info[1]:
            prop = info[1] / max(1, info[2])
            if abs(prop - 1200/628) / (1200/628) > 0.08:
                aviso = (" Atenção: foto %dx%d fora de 1200x628 — ela "
                         "aparece INTEIRA (sem corte), com fundo nas "
                         "laterais." % (info[1], info[2]))
        nome = re.sub(r"[^A-Za-z0-9._-]+", "-", Path(caminho).name)
        rel = "slides/" + nome
        if (ROOT / rel).exists() or rel in estado.pendentes:
            if not messagebox.askyesno("Foto já existe",
                    "Já existe %s. Substituir ao aplicar?" % rel):
                return
        with estado.lock:
            estado.pendentes[rel] = Path(caminho)
        campos_slide["imagem"].set(rel)
        status.set("Foto escolhida (só na memória). Atualize a prévia para ver; SÓ APLICAR copia para slides/." + aviso)

    # Duas linhas: NOVO COMERCIAL grande ocupando o topo e as
    # ações curtas dividindo a largura. Numa fileira só, os
    # botões da direita saíam da janela mínima/escala grande.
    for coluna in range(4):
        botoes.columnconfigure(coluna, weight=1, uniform="slides")
    tk.Button(botoes, text="＋ NOVO COMERCIAL", command=adicionar,
              font=("", 12, "bold"), bg="#1b7f3b", fg="white",
              activebackground="#14632e", activeforeground="white",
              padx=18, pady=8, cursor="hand2").grid(
                  row=0, column=0, columnspan=4, sticky="ew",
                  pady=(0, 6))
    for coluna, (texto, cmd) in enumerate(
            [("Remover", remover), ("Subir", lambda: mover(-1)),
             ("Descer", lambda: mover(1)), ("Foto…", foto_slide)]):
        ttk.Button(botoes, text=texto, command=cmd).grid(
            row=1, column=coluna, sticky="ew",
            padx=(0 if coluna == 0 else 3, 0))
    refrescar_lista(0 if slides_estado else None)

    # Rodapé já criado e empacotado ANTES das abas (acima):
    # nunca sai da janela. Os botões da barra entram no fim.

    def abrir_previa():
        webbrowser.open(url_previa)

    def descartar():
        try:
            novo = parse_config(ler_config()[0])
        except (ConfigNaoEntendido, ValueError, OSError) as exc:
            messagebox.showerror("config.js não entendido", str(exc))
            status.set("Descartar recusado: " + str(exc))
            return
        cfg_gravado[0] = dict(novo)
        suprimir_edicao[0] = True
        with estado.lock:
            estado.cfg = novo
            estado.pendentes = {}
        for campo, var in vars_texto.items():
            var.set(str(novo.get(campo, "")))
        for campo, var in vars_bool.items():
            var.set(bool(novo.get(campo)))
        for cor in CORES:
            vars_cor[cor].set(novo["cores"].get(
                cor, "" if cor == "cartao" else "#000000"))
        for chave, _r, padrao, _t in TEXTOS_TELA:
            vars_textos_tela[chave].set(novo.get("textos", {}).get(chave, padrao))
        for chave, _r, padrao, _mi, _ma in TAMANHOS_TELA:
            vars_tamanhos[chave].set(str(novo.get("tamanhos", {}).get(chave, padrao)))
        var_volume.set(str(novo["volumeInicial"]))
        var_lat.set(str(novo["latitude"]))
        var_lon.set(str(novo["longitude"]))
        avisos_slide.clear()
        slides_estado[:] = [dict(s) for s in novo["slides"]]
        refrescar_lista(0 if slides_estado else None)
        suprimir_edicao[0] = False
        ultima_edicao[0] = None
        estado.mudou()
        atualizar_indicador()
        status.set("Descartado: prévia voltou ao que está gravado no projeto.")

    aplicando = [False]
    def aplicar_agora(confirmar=True, automatico=False, gerar_zip=False,
                      aviso_extra=None):
        if aplicando[0]:
            status.set("Já há uma gravação em andamento — aguarde.")
            return False
        aplicando[0] = True
        try:
            return _aplicar_agora(confirmar, automatico, gerar_zip, aviso_extra)
        finally:
            aplicando[0] = False
    def _aplicar_agora(confirmar=True, automatico=False, gerar_zip=False,
                       aviso_extra=None):
        """Grava na pasta; zip só se gerar_zip. Automático nunca gera zip.
        chamado com a opção ligada, mudança válida e inatividade."""
        try:
            erro_disco = erro_config(ler_config()[0])
        except (ValueError, OSError) as exc:
            erro_disco = str(exc)
        if erro_disco:
            # Fail-closed: config em disco não entendido recusa
            # Aplicar E o salvar automático, sem gravar nada.
            if automatico:
                status.set("Salvar automático recusado: " + erro_disco)
            else:
                messagebox.showerror("config.js não entendido", erro_disco)
                status.set("Aplicar recusado: " + erro_disco)
            return False
        novo = coletar()
        avisos_aplicar = list(avisos_coleta)
        if aviso_extra and aviso_extra not in avisos_aplicar:
            avisos_aplicar.append(aviso_extra)
        with estado.lock:
            pendentes_validar = dict(estado.pendentes)
        erros = validar(novo, raiz=ROOT, pendentes=pendentes_validar)
        if erros:
            if automatico:
                status.set("Salvar automático aguardando correção: "
                           + erros[0])
            else:
                messagebox.showerror("Confira antes de aplicar",
                                     "\n".join(erros))
            return False
        if confirmar and not messagebox.askyesno(
                "Aplicar",
                ("Gravar as mudanças no projeto e gerar o zip de publicação?\n"
                 if gerar_zip else
                 "Só aplicar: gravar as mudanças na pasta, SEM gerar zip?\n")
                + (("Avisos de conversão:\n- "
                    + "\n- ".join(avisos_coleta) + "\n")
                   if avisos_coleta else "")
                + "(O config.js atual ganha backup datado antes.)"):
            return False
        try:
            with estado.lock:
                pendentes = dict(estado.pendentes)
            zip_path = aplicar(ROOT, novo, pendentes, gerar_zip=gerar_zip,
                               progresso=lambda m: (status.set(m), root.update_idletasks()))
            with estado.lock:
                estado.cfg = novo
                estado.pendentes = {}
            cfg_gravado[0] = coletar()
            # Campos passam a mostrar o número já convertido (o
            # aviso já foi mostrado na confirmação/status).
            avisos_slide.clear()
            suprimir_edicao[0] = True
            try:
                var_volume.set(str(novo["volumeInicial"]))
                var_lat.set("%g" % novo["latitude"])
                var_lon.set("%g" % novo["longitude"])
                for chave, _r, _p, _mi, _ma in TAMANHOS_TELA:
                    vars_tamanhos[chave].set(
                        str(novo["tamanhos"][chave]))
                carregar_slide()
            finally:
                suprimir_edicao[0] = False
            cfg_gravado[0] = coletar()
            ultima_edicao[0] = None
            estado.mudou()
            atualizar_indicador()
            if gerar_zip:
                status.set("Aplicado! Zip pronto para publicar: "
                           + zip_path.name)
                if not automatico:
                    messagebox.showinfo(
                        "Aplicado",
                        "Mudanças gravadas.\nZip pronto para publicar "
                        "(sem o editor):\n" + str(zip_path))
            else:
                status.set(("Salvo automaticamente após inatividade "
                            "(sem zip). " if automatico else
                            "Só aplicado na pasta, sem gerar zip. ")
                           + (("Avisos de conversão: "
                               + " ".join(avisos_aplicar) + " ")
                              if avisos_aplicar else "")
                           + "Para publicar, use 'APLICAR e gerar zip'.")
                if not automatico:
                    messagebox.showinfo(
                        "Só aplicado",
                        "Mudanças gravadas na pasta do projeto.\n"
                        "Nenhum zip foi gerado.")
            return True
        except Exception as exc:
            if not automatico:
                messagebox.showerror("Não consegui aplicar", str(exc))
            status.set("Erro ao aplicar: " + str(exc))
            return False

    def aplicar_gui():
        aplicar_agora(confirmar=True, gerar_zip=True)
    def so_aplicar_gui():
        aplicar_agora(confirmar=True, gerar_zip=False)

    def modal_aberto():
        try:
            return root.grab_current() is not None
        except Exception:
            return False

    def verificar_autosave():
        if modal_aberto():
            # Diálogo modal aberto (fechar/aplicar/cor/foto): não
            # dispara e o tempo com o modal aberto não conta como
            # inatividade — a contagem recomeça ao fechar.
            if ultima_edicao[0] is not None:
                ultima_edicao[0] = time.monotonic()
            root.after(1000, verificar_autosave)
            return
        segundos, aviso_seg = real_gui(var_autosave_seg.get(),
                                       "Salvar automático")
        if not isinstance(segundos, float) or \
                not (5 <= segundos <= 600):
            if var_autosave.get():
                status.set("Salvar automático: segundos precisa estar "
                           "entre 5 e 600 (digitado: %s) — nada será "
                           "salvo sozinho."
                           % resumo_digitado(var_autosave_seg.get()))
            root.after(1000, verificar_autosave)
            return
        if aviso_seg and var_autosave.get():
            # Conversão visível uma vez: campo passa a mostrar o
            # número lido e o status diz o que aconteceu.
            var_autosave_seg.set("%g" % segundos)
            status.set(aviso_seg)
        if deve_autosalvar(bool(var_autosave.get()), segundos,
                           ultima_edicao[0], time.monotonic(),
                           esta_sujo(), not validar(coletar(), raiz=ROOT, pendentes=dict(estado.pendentes)),
                           modal_aberto=modal_aberto()):
            if not aplicar_agora(confirmar=False, automatico=True,
                                 aviso_extra=aviso_seg):
                ultima_edicao[0] = time.monotonic()  # tenta de novo depois
        elif var_autosave.get() and esta_sujo() and validar(coletar(), raiz=ROOT, pendentes=dict(estado.pendentes)):
            # Ligado mas inválido: avisa sem gravar nada.
            if ultima_edicao[0] is not None and \
                    time.monotonic() - ultima_edicao[0] >= segundos:
                status.set("Salvar automático aguardando correção: "
                           + validar(coletar(), raiz=ROOT, pendentes=dict(estado.pendentes))[0])
                ultima_edicao[0] = time.monotonic()
        root.after(1000, verificar_autosave)

    def fechar():
        if decisao_ao_fechar(esta_sujo()) == "fechar":
            root.destroy()
            return
        janela = tk.Toplevel(root)
        janela.title("Alterações não aplicadas")
        janela.transient(root)
        janela.grab_set()
        ttk.Label(janela, text="Há alterações não aplicadas.\n"
                  "Aplicar grava na pasta sem gerar zip; Descartar perde as "
                  "alterações; Cancelar volta a editar.",
                  padding=12).pack()
        linha = ttk.Frame(janela, padding=10)
        linha.pack()

        def escolher(acao):
            janela.destroy()
            if acao == "aplicar":
                if aplicar_agora(confirmar=False):
                    root.destroy()
            elif acao == "descartar":
                root.destroy()
            # cancelar: continua editando, nada gravado
        ttk.Button(linha, text="Aplicar",
                   command=lambda: escolher("aplicar")).pack(side="left", padx=4)
        ttk.Button(linha, text="Descartar",
                   command=lambda: escolher("descartar")).pack(side="left", padx=4)
        ttk.Button(linha, text="Cancelar",
                   command=lambda: escolher("cancelar")).pack(side="left", padx=4)
        janela.protocol("WM_DELETE_WINDOW", janela.destroy)

    # Botões de ação em grade: 4 numa linha quando cabem, 2x2 em
    # janela estreita/escala grande — nenhum cortado nem fora.
    ttk.Style(root).configure("Barra.TButton", padding=(4, 4))
    botoes_barra = [
        ttk.Button(barra, text="Abrir prévia no navegador",
                   command=abrir_previa, style="Barra.TButton"),
        ttk.Button(barra, text="SÓ APLICAR (sem zip)",
                   command=so_aplicar_gui, style="Barra.TButton"),
        ttk.Button(barra, text="APLICAR e gerar zip",
                   command=aplicar_gui, style="Barra.TButton"),
        ttk.Button(barra, text="DESCARTAR", command=descartar,
                   style="Barra.TButton"),
    ]
    _barra_estado = [None]
    def _ajustar_barra(evento=None):
        largura = barra.winfo_width()
        if largura <= 1:
            return
        pedidos = [b.winfo_reqwidth() for b in botoes_barra]
        # Uma linha se couber; senão 2x2 (empilhar 4 estouraria
        # a altura e empurraria botões para fora da janela).
        modo = "uma" if largura >= sum(pedidos) + 24 else "duas"
        if modo == _barra_estado[0]:
            return
        _barra_estado[0] = modo
        if modo == "duas":
            # 2 colunas com largura proporcional ao maior rótulo
            # de cada coluna: nenhum texto cortado.
            barra.columnconfigure(0, weight=max(pedidos[0], pedidos[2]),
                                  uniform="")
            barra.columnconfigure(1, weight=max(pedidos[1], pedidos[3]),
                                  uniform="")
            barra.columnconfigure(2, weight=0, uniform="")
            barra.columnconfigure(3, weight=0, uniform="")
            for i, botao in enumerate(botoes_barra):
                botao.grid(row=i // 2, column=i % 2, columnspan=1,
                           sticky="ew",
                           padx=(0, 4) if i % 2 == 0 else (4, 0),
                           pady=(0, 4) if i < 2 else 0)
        else:
            for i, botao in enumerate(botoes_barra):
                barra.columnconfigure(i, weight=pedidos[i], uniform="")
                botao.grid(row=0, column=i, columnspan=1, sticky="ew",
                           padx=(0, 4) if i < 3 else 0, pady=0)
    barra.bind("<Configure>", _ajustar_barra)
    _ajustar_barra()

    atualizar_indicador()
    if "://" in str(cfg.get("logo", "")):
        status.set("Aviso: a logo atual é endereço da internet. "
                   "Logo precisa ser arquivo local PNG para gerar "
                   "ícones/og e publicar — use 'Trocar logo…' e "
                   "escolha o PNG no computador.")
    if aviso_cp1252:
        status.set("Aviso: config.js estava em cp1252 (acentos antigos). "
                   "Ele foi lido; ao APLICAR, é regravado em UTF-8.")
        messagebox.showwarning("config.js em cp1252",
            "O config.js estava salvo em cp1252. Foi lido sem perder "
            "nada; ao aplicar, será regravado em UTF-8.")
    root.protocol("WM_DELETE_WINDOW", fechar)
    root.after(1000, verificar_autosave)
    root.after(600, abrir_previa)
    root.mainloop()
    servidor.shutdown()
    return 0


if __name__ == "__main__":
    sys.exit(main())
