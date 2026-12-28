"""Extract current result numbers and pages, and check the Lean audit coverage."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "lean"
AUDITS = {
    "Main": "Audit.lean",
    "Joint": "Rule54/kernel/Audit.lean",
    "453": "Strong/Rule453/AuditStrong.lean",
    "461": "Strong/Rule461/AuditStrong.lean",
}
# Each row identifies a typeset label, a checker and one public entry point.
# A declaration may be written relative to an enclosing namespace.
RESULTS = {
    "finite-start": [
        ("thm:strong", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule453"),
        ("thm:strong", "453", "Strong/Rule453/StrongPair", "CA.Strong.rule1739"),
        ("thm:strong", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule461"),
        ("thm:strong", "461", "Strong/Rule461/StrongPair", "CA.Strong.rule1227"),
        ("prop:confined", "Joint", "Rule54/Counts", "Detector.Counts.confined"),
        ("prop:confined", "Joint", "Rule54/Box", "Detector.Counts.TwoStep.more"),
        ("prop:confined", "Joint", "Rule54/Box", "Detector.Counts.TwoStep.total"),
        ("sec:related", "453", "Strong/Common/NoLast", "Stream15.NoLast.extended"),
        ("sec:related", "453", "Strong/Common/OneLine", "CA.OneLine.port_read"),
        ("sec:related", "453", "Strong/OnePort", "CA.OnePort.port_read"),
        ("sec:related", "453", "Strong/Common/Together", "CA.Together.clock"),
        ("sec:related", "453", "Strong/Common/Together", "CA.Together.prefixQuiet"),
        ("sec:related", "453", "Strong/Common/Together", "CA.Together.data"),
        ("sec:related", "453", "Strong/Common/Together", "CA.Together.blank"),
        ("sec:related", "453", "Strong/Common/Together", "CA.Together.timing"),
        ("prop:flight", "453", "Strong/Common/Flight", "CA.Gate.Flight.unique"),
        ("sec:list", "453", "Strong/Common/SeedList", "CA.Strong.sites_eq"),
        ("sec:list", "453", "Strong/Common/SeedList", "CA.Strong.cell_correct"),
        ("sec:list", "453", "Strong/Common/SeedList", "CA.Loader.Smaller.packet_count"),
    ],
    "intrinsic": [
        ("thm:A", "Main", "TheoremA", "CA.theorem_A_all"),
        ("thm:A", "Main", "TheoremA", "CA.table_A"),
        ("thm:A", "Main", "TheoremA", "CA.hostCosts_distinct"),
        ("thm:A", "Main", "TheoremA", "CA.rows_valid"),
        ("thm:A", "Main", "TheoremA", "CA.printed_costs"),
        ("thm:A", "Main", "TheoremA", "CA.banks_binary_exact"),
        ("thm:B", "Main", "Universal/Signals", "CA.theorem_B"),
        ("thm:B", "Main", "Universal/Signals", "CA.theorem_B_independent"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.simple"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.independent"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.low_bits"),
        ("sec:8", "Main", "Universal/Independence", "CA.Independence.count"),
        ("lem:1", "Main", "Universal/Widths", "CA.Widths.thin"),
        ("lem:1", "Main", "Universal/Widths", "CA.Widths.all_widths"),
        ("lem:1", "Main", "Universal/Signals", "CA.banks_signal_rules"),
        ("lem:1", "Main", "Universal/Signals", "CA.wide_signal_rules"),
        ("lem:1", "Main", "Universal/Signals", "CA.two_phase_rules"),
        ("lem:2", "Main", "Universal/CrossingBlocks", "CA.blocks13_exact"),
        ("tab:lookup", "Main", "Universal/WaveKinds", "CA.wave_kinds"),
        ("tab:lookup", "Main", "Universal/WaveKinds", "CA.nine_examples"),
        ("tab:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.lookup3312"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_layout"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_timing"),
        ("fig:3312", "Main", "Universal/WaveKinds", "CA.WaveExample.example_update"),
        ("sec:radius", "Main", "Universal/Radius", "CA.Route.size"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_universal"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_exact"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_vn_exact"),
        ("thm:C", "Main", "Universal/Crossing", "CA.planar_binary_exact"),
        ("sec:7", "Main", "Theorem252", "CA.R252Tiles.binary_cross"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.small_universal"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.universal64"),
        ("sec:small", "Main", "Universal/SmallStreet", "CA.SmallStreet.noSingleKind"),
        ("sec:small", "Main", "Universal/Single", "CA.SmallStreet.noSingleKindU"),
        ("sec:small", "Main", "Universal/Checker", "CA.SmallStreet.Storage.two_pictures"),
        ("sec:small", "Main", "Universal/Checker", "CA.SmallStreet.Checker.universal_rule64"),
        ("prop:42", "Main", "Universal/RadiusThree", "CA.RadiusThree.binary"),
        ("prop:42", "Main", "Universal/Radius42", "CA.Radius42.binary"),
        ("prop:42", "Main", "Universal/Radius42", "CA.Radius42.bound"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Four.universal_four"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.universal_six"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Four.fixed"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.fixed"),
        ("prop:targets", "Main", "Universal/Six", "CA.SmallStreet.Six.checker"),
        ("prop:targets", "Main", "Universal/Four", "CA.SmallStreet.Storage.binary"),
        ("lem:5", "Main", "Universal/Tiles", "CA.TileSet.runs_U"),
        ("lem:5", "Main", "Universal/BlinkTiles", "CA.BlinkTiles.runs_U"),
        ("lem:4", "Main", "Universal/Clock/Bound", "CA.Clock.Compiled.bound"),
    ],
    "census": [
        ("thm:E", "Joint", "Rule54/Complete", "Detector.rule54_fixed_grid"),
        ("thm:E", "Joint", "Rule54/Offsets", "Detector.Program.offsets"),
        ("thm:F", "Joint", "Rule54/Direct54", "CA.Weak.Staggered.certified"),
        ("thm:F", "Joint", "Rule54/Direct54", "CA.Weak.Staggered.full_read"),
        ("thm:F", "Joint", "Rule54/LowerBound", "CA.Weak.rule54_bound"),
        ("thm:D", "Main", "TheoremD", "CA.table_D"),
        ("thm:D", "Main", "TheoremD", "CA.theorem_D"),
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.readout"),
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.runs"),
        ("prop:two81", "Main", "Universal/Stripe81/Two", "CA.Stripe.Two.exchanged"),
        ("thm:tower54", "Joint", "Rule54/LowerBound", "CA.Weak.circuits"),
        ("thm:tower54", "Joint", "Rule54/LowerBound", "CA.Weak.all_towers54"),
        ("prop:unconditional", "Joint", "Rule54/LowerBound", "CA.Weak.census_bound"),
        ("sec:cook", "Joint", "Rule54/CookTransfer", "CA.Weak.circuit"),
        ("prop:unconditional", "Joint", "Rule54/LowerBound", "CA.Weak.unconditional_bound"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_no_shifted_switching"),
        ("prop:2", "Main", "Universal/Freezing", "CA.freezing_not_intrinsically_universal"),
        ("prop:2", "Joint", "Rule54/UniversalCount", "CA.Weak.separation"),
        ("prop:strip110", "Joint", "Rule54/ShieldTransfer", "CA.Weak.strip110_read"),
        ("sec:strip110", "Joint", "Rule54/UniversalCount", "CA.Weak.lower_bound"),
        ("sec:finite", "Joint", "Rule54/BandTransfer", "CA.Band.extra"),
        ("sec:finite", "Joint", "Rule54/BandCount", "Detector.Counts.band_count"),
        ("sec:finite", "Joint", "Rule54/Box", "Detector.Counts.TwoStep.more"),
        ("sec:finite", "Joint", "Rule54/Box", "Detector.Counts.TwoStep.total"),
    ],
}
KINDS = {"thm": "Theorem", "lem": "Lemma", "prop": "Proposition", "sec": "Section",
         "fig": "Figure", "tab": "Table"}


def link(file, name, audit):
    path = LEAN / (file + ".lean")
    decl = re.search(r"^theorem ((?:\w+\.)*" + name.split(".")[-1] + r")\b", path.read_text(), re.M)
    if not decl or not name.endswith(decl[1]):
        raise ValueError(f"Cannot locate {name} in {path}")
    checker = LEAN / AUDITS[audit]
    if not re.search("``" + re.escape(name) + r"\b", checker.read_text()):
        raise ValueError(f"{name} missing from {checker}")
    line = 1 + path.read_text().count("\n", 0, decl.start())
    return f"[{name}](../lean/{file}.lean#L{line})"


def check_intrinsic_tables():
    """Compare printed digits and physical dimensions with the audited literals."""
    paper = (ROOT / "intrinsic/intrinsic.tex").read_text()

    def table(label):
        text = paper.split(r"\label{" + label + "}", 1)[1].split(r"\bottomrule", 1)[0]
        for row in text.splitlines():
            if "&" in row:
                yield [col.strip() for col in row.split(r"\\", 1)[0].split("&")]

    def plain(text):
        return re.sub(r"\\textbf\{([^{}]+)\}", r"\1", text)

    rows = []
    for j, digits, *cells in table("tab:3312"):
        if not j.isdecimal():
            continue
        expected = format(len(rows), "03b")[::-1]
        if int(j) != len(rows) or digits != expected:
            raise ValueError(f"Unexpected lookup index {j} or binary digits {digits}")
        rows.append("".join(map(plain, cells)))

    lean = (LEAN / "Universal/WaveKinds.lean").read_text()
    witness = lean.split("theorem lookup3312", 1)[1].split(":= by", 1)[0]
    tested = ["".join(re.findall("[XD]", row))
              for row in re.findall(r"\[([XD,\s]+)\]", witness)]
    if rows != tested or len(rows) != 8 or any(len(row) != 8 for row in rows):
        raise ValueError("The printed veto matrix differs from CA.WaveExample.lookup3312")

    numbers = {}
    for rule, *_, exchange in table("thm:A"):
        if exchange.isdecimal():
            numbers[int(plain(rule).split()[0])] = int(exchange)
    printed = []
    for rules, _, _, width, ticks, *rest in table("lem:5"):
        if width.isdecimal():
            for rule in map(int, rules.split(",")):
                printed.append((rule, numbers[rule], int(width), int(ticks)))
    costs = (LEAN / "TheoremA.lean").read_text().split("def hostCosts", 1)[1]
    costs = costs.split("theorem hostCosts_distinct", 1)[0]
    certified = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([0-9,\s]+)⟩", costs)]
    if sorted(printed) != sorted(certified) or len(numbers) != 13 or len(certified) != 13:
        raise ValueError("The rule numbers, exchanges or costs differ from CA.hostCosts")


def generate():
    check_intrinsic_tables()
    yield "# From each paper to Lean\n"
    yield ("Generated by [proofs.py](proofs.py) with the page and result numbers "
           "from the three PDFs’ LaTeX builds. Each entry points to a declaration "
           "and the build that audits it. See [build instructions](README.md).\n")
    for number, (paper, rows) in zip(("I", "II", "III"), RESULTS.items()):
        doc = f"{paper}/{paper}"
        labels = {m[1]: (m[2], m[3]) for m in re.finditer(
            r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", (ROOT / (doc + ".aux")).read_text())}
        yield f"## Paper {number} · [{paper}]({doc}.pdf)\n"
        yield "| Result | Page | Declaration | Audit |"
        yield "|---|---:|---|---|"
        for label, audit, file, name in sorted(rows, key=lambda row: int(labels[row[0]][1])):
            kind = KINDS[label.split(":")[0]]
            result, page = labels[label]
            decl = link(file, name, audit)
            yield (f"| {kind} {result} | [{page}]({doc}.pdf#page={page}) | "
                   f"{decl} | [{audit}](../lean/{AUDITS[audit]}) |")
        yield ""
    yield ("The confinement entries prove the invariants and counts. Paper I gives the decision "
           "procedure and logspace bound. The port results assume scheduled inputs. "
           "The clock bound assumes a valid schedule. The larger census bound assumes Cook’s compiler. "
           "The band theorem treats the 32 additions. The transfer for the original 50 and the "
           "point-prediction result are written arguments.\n")


if __name__ == "__main__":
    (ROOT / "proofs.md").write_text("\n".join(generate()))
