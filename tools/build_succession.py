#!/usr/bin/env python3
"""Tie the intestate-succession kernel to lines of the Civil Code.

Book Six writes the rules this slice turns into functions:

- articles 1261-1265 name the five queues, each line starting with
  ``У <ordinal> чергу право на спадкування за законом``;
- article 1267, part 1, makes the shares of heirs by law equal;
- article 1266, part 5, divides the share of a dead relative equally
  between the persons who inherit by representation;
- article 1275, part 2, passes the share of an heir by law who refused
  to the other heirs of the same queue, equally;
- article 1241, part 1, writes the mandatory share as one half of the
  share the person would take by law.

Only these wordings are read. ``рівними`` and ``порівну`` on a line that names a will
(articles 1275 and 1278) concern heirs under a will and stay in JSON. A share word outside these rules stops the build.

Lines after ``## ПРИКІНЦЕВІ ТА ПЕРЕХІДНІ ПОЛОЖЕННЯ`` are not read as articles.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "19efb0127dc0829e390e164e9a661e62ed630a57"
SOURCE_SHA256 = "184b845653f32d17671e1b3c05a9bb6b317c15af107d60e65493cc0f3cc5e195"
NREG = "435-15"
EDITION_DATE = "2026-08-05"
EXPECTED_ARTICLES = 1329
BOOK_LINE = 18668
FINAL_LINE = 19997
BOOK_HEADING = "## КНИГА ШОСТА СПАДКОВЕ ПРАВО"

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
SECTION_RE = re.compile(r"^#{1,5}\s+\S")
PART_RE = re.compile(r"^(\d+)\\\.(?:\s|$)")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")

QUEUE_WORDS = {"першу": 1, "другу": 2, "третю": 3, "четверту": 4, "п'яту": 5}
QUEUE_TAIL = ["право", "на", "спадкування", "за", "законом"]
HALF_STEM = "половин"
OTHER_SHARE_STEMS = ("чверт", "третин")
EQUAL_WORD = "рівними"
EQUALLY_WORD = "порівну"
WILL_STEM = "заповіт"


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def article_label(key: tuple[int, ...]) -> str:
    return "-".join(str(part) for part in key)


def soften(line: str) -> str:
    text = (
        line.replace("\u2019", "'")
        .replace("\u2018", "'")
        .replace("\u02bc", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ',\s]", " ", text)
    text = re.sub(r"(?<!\d),|,(?!\d)", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def window(tokens: list[str], start: int, end: int) -> str:
    return " ".join(tokens[start:end])




def base_record(article: dict, line_no: int, pos: int) -> dict:
    return {
        "article": article["article"],
        "key": list(article["key"]),
        "code": article["code"],
        "headingOrdinal": article["headingOrdinal"],
        "part": article["part"],
        "line": line_no,
        "excluded": article["excluded"],
        "pos": pos,
    }


def rules_in(tokens: list[str]) -> list[tuple[int, dict]]:
    found: list[tuple[int, dict]] = []
    for index, token in enumerate(tokens):
        if token == "чергу" and index >= 2 and tokens[index - 2] == "у":
            if tokens[index + 1 : index + 6] != QUEUE_TAIL:
                continue
            queue = QUEUE_WORDS.get(tokens[index - 1])
            if queue is None:
                raise ParseError(f"queue word: {tokens[index - 1]}")
            found.append(
                (
                    index,
                    {
                        "role": "queue",
                        "queue": queue,
                        "phrase": window(tokens, index - 2, index + 6),
                    },
                )
            )
        elif token == EQUAL_WORD:
            if index == 0 or tokens[index - 1] != "є":
                raise ParseError("equal shares without the verb")
            in_will = any(item.startswith(WILL_STEM) for item in tokens)
            if not in_will and "законом" not in tokens:
                raise ParseError("equal shares without heirs by law")
            found.append(
                (
                    index,
                    {
                        "role": "outside" if in_will else "equal",
                        "kind": "will" if in_will else "heirs",
                        "phrase": window(tokens, max(0, index - 8), index + 1),
                    },
                )
            )
        elif token == EQUALLY_WORD:
            in_will = any(item.startswith(WILL_STEM) for item in tokens)
            if "представлення" in tokens and "ділиться" in tokens and not in_will:
                role, kind = "equal", "representation"
            elif "відмовився" in tokens and "розподіляється" in tokens and in_will:
                role, kind = "outside", "will"
            elif "відмовився" in tokens and "розподіляється" in tokens and "законом" in tokens:
                role, kind = "equal", "refusal"
            else:
                raise ParseError("equal division outside representation and refusal")
            found.append(
                (
                    index,
                    {
                        "role": role,
                        "kind": kind,
                        "phrase": window(tokens, max(0, index - 6), index + 1),
                    },
                )
            )
        elif token.startswith(HALF_STEM):
            if token != "половину" or tokens[index + 1 : index + 2] != ["частки"]:
                raise ParseError(f"half without a share: {token}")
            if "обов'язкова" not in tokens or "законом" not in tokens:
                raise ParseError("half of a share outside the mandatory share")
            found.append(
                (
                    index,
                    {
                        "role": "mandatory",
                        "num": 1,
                        "den": 2,
                        "phrase": window(tokens, index, index + 2),
                    },
                )
            )
        elif any(token.startswith(stem) for stem in OTHER_SHARE_STEMS):
            raise ParseError(f"unclassified share word: {token}")
    return found


def walk(lines: list[str]) -> dict:
    records: list[dict] = []
    article: dict | None = None
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    struck = False
    if lines[BOOK_LINE - 1] != BOOK_HEADING:
        raise ParseError("Book Six does not start on the pinned line")
    for line_no, line in enumerate(lines, 1):
        opening = "/\\*" in line
        closing = "\\*/" in line
        if line.lstrip().startswith(">"):
            if closing:
                struck = False
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            article = {
                "article": article_label(key),
                "key": key,
                "code": code_of(key),
                "headingOrdinal": seen[key],
                "part": None,
                "excluded": "виключено" in heading.group(2).lower(),
            }
            struck = (struck or opening) and not closing
            continue
        if SECTION_RE.match(line):
            article = None
            struck = (struck or opening) and not closing
            continue
        inside = struck or opening
        struck = (struck or opening) and not closing
        if inside or article is None:
            continue
        part = PART_RE.match(line)
        if part:
            article["part"] = int(part.group(1))
        if line_no < BOOK_LINE:
            continue
        soft = soften(line)
        if not soft:
            continue
        try:
            found = rules_in(soft.split())
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        for pos, item in found:
            record = base_record(article, line_no, pos)
            record.update(item)
            records.append(record)
    if headings != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {headings} != {EXPECTED_ARTICLES}")
    grouped: dict[tuple[int, int, str], list[dict]] = defaultdict(list)
    for record in records:
        grouped[(record["code"], record["headingOrdinal"], record["role"])].append(record)
    for group in grouped.values():
        group.sort(key=lambda item: (item["line"], item["pos"]))
        for index, record in enumerate(group, 1):
            record["index"] = index
    return {"records": records, "headings": headings}


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def skeleton_groups(skeleton: Path) -> dict[int, list[dict]]:
    data = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in data["acts"] if item["slug"] == NREG)
    if act["lean"] != "civil":
        raise ParseError("skeleton lean name changed")
    if len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton article count changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    return groups


def check_against_skeleton(records: list[dict], groups: dict[int, list[dict]]) -> None:
    for record in records:
        group = groups.get(record["code"])
        if not group:
            raise ParseError(f"line {record['line']}: code {record['code']} is not a civil-code article")
        ordinal = record["headingOrdinal"]
        if ordinal < 1 or ordinal > len(group):
            raise ParseError(f"line {record['line']}: heading ordinal {ordinal} for {record['code']}")
        article = group[ordinal - 1]
        if article["key"] != record["key"] or article["excluded"] != record["excluded"]:
            raise ParseError(f"line {record['line']}: article {record['article']} does not match the skeleton")


def export_record(record: dict) -> dict:
    out = {
        "article": record["article"],
        "key": record["key"],
        "code": record["code"],
        "headingOrdinal": record["headingOrdinal"],
        "part": record["part"],
        "index": record["index"],
        "line": record["line"],
        "role": record["role"],
        "excluded": record["excluded"],
        "phrase": record["phrase"],
    }
    for field in ("queue", "kind", "num", "den"):
        if field in record:
            out[field] = record[field]
    return out


EXPECTED = [
    (19025, "1241", 1, "mandatory", (1, 2)),
    (19340, "1261", 1, "queue", 1),
    (19346, "1262", 1, "queue", 2),
    (19352, "1263", 1, "queue", 3),
    (19358, "1264", 1, "queue", 4),
    (19364, "1265", 1, "queue", 5),
    (19370, "1265", 2, "queue", 5),
    (19391, "1266", 5, "equal", "representation"),
    (19400, "1267", 1, "equal", "heirs"),
    (19529, "1275", 1, "outside", "will"),
    (19532, "1275", 2, "equal", "refusal"),
    (19538, "1275", 4, "outside", "will"),
    (19592, "1278", 1, "outside", "will"),
]


def signature(record: dict) -> tuple:
    if record["role"] == "queue":
        value: object = record["queue"]
    elif record["role"] == "mandatory":
        value = (record["num"], record["den"])
    else:
        value = record["kind"]
    return (record["line"], record["article"], record["part"], record["role"], value)


def check_corpus(data: dict) -> None:
    got = [signature(record) for record in data["records"]]
    if got != EXPECTED:
        raise ParseError(f"records {got}")
    if data["counts"] != {"queue": 6, "equal": 3, "mandatory": 1, "outside": 3}:
        raise ParseError(f"counts {data['counts']}")
    for record in data["records"]:
        if record["line"] < BOOK_LINE or record["line"] >= FINAL_LINE:
            raise ParseError("record outside Book Six")
        if record["excluded"]:
            raise ParseError("record under an excluded heading")


def self_test() -> None:
    def parse(text: str) -> list[dict]:
        return [item for _pos, item in rules_in(soften(text).split())]

    first = parse(
        "1\\. У першу чергу право на спадкування за законом мають діти спадкодавця."
    )
    if len(first) != 1 or first[0]["role"] != "queue" or first[0]["queue"] != 1:
        raise ParseError(f"first queue {first}")
    fifth = parse(
        "2\\. У п’яту чергу право на спадкування за законом одержують утриманці спадкодавця."
    )
    if len(fifth) != 1 or fifth[0]["queue"] != 5:
        raise ParseError(f"fifth queue {fifth}")
    equal = parse("1\\. Частки у спадщині кожного із спадкоємців за законом є рівними.")
    if len(equal) != 1 or equal[0]["role"] != "equal" or equal[0]["kind"] != "heirs":
        raise ParseError(f"equal {equal}")
    will = parse(
        "1\\. Частки кожного спадкоємця у спадщині є рівними, якщо спадкодавець "
        "у заповіті сам не розподілив спадщину між ними."
    )
    if len(will) != 1 or will[0]["role"] != "outside":
        raise ParseError(f"will {will}")
    stem = parse(
        "5\\. Якщо спадкування за правом представлення здійснюється кількома особами, "
        "частка їхнього померлого родича ділиться між ними порівну."
    )
    if len(stem) != 1 or stem[0]["kind"] != "representation":
        raise ParseError(f"representation {stem}")
    refusal = parse(
        "2\\. Якщо від прийняття спадщини відмовився один із спадкоємців за законом з тієї черги, "
        "яка має право на спадкування, частка у спадщині, яку він мав право прийняти, переходить "
        "до інших спадкоємців за законом тієї ж черги і розподіляється між ними порівну."
    )
    if len(refusal) != 1 or refusal[0]["role"] != "equal" or refusal[0]["kind"] != "refusal":
        raise ParseError(f"refusal {refusal}")
    will_refusal = parse(
        "1\\. Якщо від прийняття спадщини відмовився один із спадкоємців за заповітом, частка "
        "переходить до інших спадкоємців за заповітом і розподіляється між ними порівну."
    )
    if len(will_refusal) != 1 or will_refusal[0]["role"] != "outside":
        raise ParseError(f"will refusal {will_refusal}")
    half = parse(
        "1\\. непрацездатні батьки спадкують, незалежно від змісту заповіту, половину частки, "
        "яка належала б кожному з них у разі спадкування за законом (обов'язкова частка)."
    )
    if len(half) != 1 or (half[0]["num"], half[0]["den"]) != (1, 2):
        raise ParseError(f"mandatory {half}")
    for phrase in (
        "2\\. Кожна наступна черга спадкоємців за законом одержує право на спадкування "
        "у разі відсутності спадкоємців попередньої черги.",
        "2\\. До обов'язкової частки у спадщині зараховується вартість речей.",
        "1\\. Внуки, правнуки спадкодавця спадкують ту частку спадщини, яка належала б за законом їхнім матері, батькові.",
    ):
        if parse(phrase):
            raise ParseError(f"unexpected rule in {phrase}")
    for phrase in (
        "спадкують третину спадщини",
        "спадкують половину спадщини",
        "У шосту чергу право на спадкування за законом мають інші особи.",
    ):
        try:
            parse(phrase)
        except ParseError:
            continue
        raise ParseError(f"unknown wording was accepted: {phrase}")
    if code_of((1267,)) != 12670000 or code_of((1241,)) != 12410000:
        raise ParseError("code_of")


def counts_of(records: list[dict]) -> dict[str, int]:
    return {
        role: sum(1 for record in records if record["role"] == role)
        for role in ("queue", "equal", "mandatory", "outside")
    }


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_part(value: int | None) -> str:
    return "0" if value is None else str(value)


def emit_common(record: dict) -> list[str]:
    return [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
    ]


def emit_queue(record: dict) -> str:
    fields = emit_common(record) + [
        f"queue := {record['queue']}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_equal(record: dict) -> str:
    kind = {"heirs": "heirs", "representation": "representation", "refusal": "refusal"}[record["kind"]]
    fields = emit_common(record) + [
        f"kind := EqualKind.{kind}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_mandatory(record: dict) -> str:
    fields = emit_common(record) + [
        f"factor := {{ num := {record['num']}, den := {record['den']} }}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_list(name: str, element: str, rows: list[str]) -> list[str]:
    if not rows:
        return [f"def {name} : List {element} := []", ""]
    return [f"def {name} : List {element} := [", *rows, "]", ""]


def emit_lean(data: dict) -> str:
    records = data["records"]
    queues = [record for record in records if record["role"] == "queue"]
    equals = [record for record in records if record["role"] == "equal"]
    mandatory = [record for record in records if record["role"] == "mandatory"]
    counts = data["counts"]
    ordinals = ", ".join(str(record["queue"]) for record in queues)
    lines = [
        "import CivilSuccession.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace CivilSuccession.Generated",
        "",
        "open CivilSuccession",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
    ]
    lines += emit_list("queueRules", "QueueRule", [emit_queue(record) for record in queues])
    lines += emit_list("equalRules", "EqualRule", [emit_equal(record) for record in equals])
    lines += emit_list(
        "mandatoryRules", "MandatoryRule", [emit_mandatory(record) for record in mandatory]
    )
    lines += [
        "theorem queue_rules_ok : queueRulesOk queueRules = true := by decide",
        "theorem equal_rules_ok : equalRulesOk equalRules = true := by decide",
        "theorem mandatory_rules_ok : mandatoryRulesOk mandatoryRules = true := by decide",
        "",
        f"theorem queue_rule_count : queueRules.length = {counts['queue']} := rfl",
        f"theorem equal_rule_count : equalRules.length = {counts['equal']} := rfl",
        f"theorem mandatory_rule_count : mandatoryRules.length = {counts['mandatory']} := rfl",
        "",
        "theorem queue_ordinals :",
        f"    queueRules.map (·.queue) = [{ordinals}] := by decide",
        "",
        "theorem every_queue_has_a_rule :",
        "    (List.range queueCount).all (fun i =>",
        "      queueRules.any (fun rule => decide (rule.queue = i + 1))) = true := by decide",
        "",
        "theorem every_equal_rule_is_stored :",
        "    equalRules.any (fun rule => rule.kind == EqualKind.heirs) = true ∧",
        "      equalRules.any (fun rule => rule.kind == EqualKind.representation) = true ∧",
        "      equalRules.any (fun rule => rule.kind == EqualKind.refusal) = true := by decide",
        "",
        "end CivilSuccession.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    source_hash = sha256(act / "source.htm")
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if source_hash != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("Civil Code source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("Civil Code meta.json does not match the pin")
    text_path = act / "text.md"
    parsed = walk(text_path.read_text(encoding="utf-8").splitlines())
    records = [export_record(record) for record in parsed["records"]]
    check_against_skeleton(records, skeleton_groups(skeleton))
    data = {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "articleCount": parsed["headings"],
        "records": records,
    }
    data["counts"] = counts_of(records)
    check_corpus(data)
    return data


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "succession.json"
    lean_path = ROOT / "CivilSuccession" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean_path.parent.mkdir(parents=True, exist_ok=True)
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    print(data["counts"])
    for record in data["records"]:
        print(
            f"L{record['line']} art {record['article']} p{record['part']} "
            f"{record['role']} {record['phrase']}"
        )


if __name__ == "__main__":
    main()
