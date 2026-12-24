using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowTailDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A linear bound on level multiplicities gives a quantitative exponential tail, and one absolute threshold makes both coloring budgets less than one.",
        H("Exponential failure sums"),
        Blocks(
            Paragraph(Text("Let U be a finite subset of an arbitrary type, R map that type to the natural numbers, and a,L be real. The variables j,m,C are natural unless specified otherwise.")),
            Node("level_exp_sum_le", "Exponential estimate from level multiplicities", DescribeRole.Theorem,
                Seq(
                D(0), Lt, F.Id("a"), Land, Sp, F.Id("a"), Le, D(1), Land, Open, Forall, Sp, F.Id("t"),
                InMacro, Sp, F.Id("U"), Comma, F.Id("L"), Le, Sp, F.Id("R"), Open, F.Id("t"), Close, Close,
                Land, Open, Forall, Sp, F.Id("j"), Comma, Bar, Operatorname, Grp(F.Id("filter")), Open,
                F.Id("t"), InMacro, Sp, F.Id("U"), Comma, F.Id("R"), Open, F.Id("t"), Close, Eq, F.Id("j"),
                Close, Bar, Le, D(2, 5), F.Id("j"), Close, Implies, Sum, Underscore,
                Grp(F.Id("t"), InMacro, Sp, F.Id("U")), Exp, Open, Minus, F.Id("aR"), Open, F.Id("t"),
                Close, Close, Le, new Formula.Fraction(Seq(D(4, 0, 0)), Seq(F.Id("a"), Caret, D(2))), Exp,
                Open, Minus, F.Id("aL"), Slash, D(2), Close),
                "Split each exponential into two equal factors. The lower bound on R supplies the factor depending on L. The remaining sum is bounded by the geometrically decaying series of levels weighted by 25j."),
            Node("exists_error_threshold", "An absolute error threshold", DescribeRole.Theorem,
                Seq(
                Exists, Sp, F.Id("C"), InMacro, Mathbb, Grp(F.Id("N")), Comma, D(5, 0), Le, Sp, F.Id("C"),
                Land, D(9, 2, 1, 6, 0, 0), Exp, Open, Minus, F.Id("C"), Slash, D(4, 8), Close, Lt, D(1),
                Land, Open, Forall, Sp, F.Id("m"), InMacro, Mathbb, Grp(F.Id("N")), Comma, D(5, 0),
                F.Id("C"), Lt, F.Id("m"), Implies, D(1, 6), Slash, F.Id("m"), Plus, D(9, 2, 1, 6, 0, 0),
                F.Id("m"), Exp, Open, Minus, Sqrt, Grp(F.Id("m")), Slash, D(2, 4, 0, 0), Close, Lt, D(1),
                Close),
                "The fair-color budget decays exponentially with C. The biased-color budget tends to zero as m tends to infinity, using exponential decay against a polynomial in the square root of m. One natural threshold satisfies both estimates."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
