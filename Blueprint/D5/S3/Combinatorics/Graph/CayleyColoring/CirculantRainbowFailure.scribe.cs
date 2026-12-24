using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowFailureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent random flips of inverse-class colors yield uniform bounds and stronger bounds on shifts complementing a symmetric baseline.",
        H("Failure mass of a cyclic shift"),
        Blocks(
            Paragraph(Text("For positive n let S,T be finite subsets of ZMod n and t,x group elements. The functions base and k map Fin n to Fin 2, p is real, i is a coordinate, and c is a color. Write R for representations, Q for translate, I for signIndex, W for colorWeights, F for shiftFailure, B for baselineColor, M for eventMass, and U for the full cyclic group. The two weight identities hold for arbitrary natural n.")),
            Node("colorWeights", "Independent flip weights", DescribeRole.Definition,
                Seq(
                F.Id("W"), Open, F.Id("base"), Comma, F.Id("p"), Comma, F.Id("i"), Comma, F.Id("c"), Close,
                Eq, Operatorname, Grp(F.Id("if")), Open, F.Id("c"), Eq, F.Id("base"), Open, F.Id("i"),
                Close, Comma, D(1), Minus, F.Id("p"), Comma, F.Id("p"), Close),
                "A coordinate keeps its baseline color with weight one minus p and switches to the other color with weight p."),
            Node("colorWeights_nonneg", "Nonnegative weights", DescribeRole.Theorem,
                Seq(
                D(0), Le, Sp, F.Id("p"), Land, Sp, F.Id("p"), Le, Sp, D(1), Slash, D(2), Implies, Sp,
                Forall, Sp, F.Id("i"), Comma, F.Id("c"), Comma, D(0), Le, Sp, F.Id("W"), Open,
                F.Id("base"), Comma, F.Id("p"), Comma, F.Id("i"), Comma, F.Id("c"), Close),
                "Both possible values are nonnegative under the stated interval."),
            Node("colorWeights_normalized", "Normalized weights", DescribeRole.Theorem,
                Seq(
                Forall, Sp, F.Id("i"), Comma, Sum, Underscore,
                Grp(F.Id("c"), InMacro, Operatorname, Grp(F.Id("Fin")), Open, D(2), Close), F.Id("W"),
                Open, F.Id("base"), Comma, F.Id("p"), Comma, F.Id("i"), Comma, F.Id("c"), Close, Eq, D(1)),
                "There are exactly two colors and their weights sum to one."),
            Node("shiftFailure", "Failure to separate a missing shift", DescribeRole.Definition,
                Seq(
                F.Id("F"), Open, F.Id("S"), Comma, F.Id("t"), Comma, F.Id("k"), Close, Iff, Forall, Sp,
                F.Id("x"), InMacro, Sp, F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Comma,
                F.Id("k"), Open, F.Id("I"), Open, F.Id("x"), Close, Close, Eq, F.Id("k"), Open, F.Id("I"),
                Open, F.Id("t"), Minus, F.Id("x"), Close, Close),
                "Every available two-step representation has equal colors on its two inverse classes."),
            Node("shiftFailure_bound", "Failure bound from a disjoint packing", DescribeRole.Theorem,
                Seq(
                F.Id("t"), Neq, Sp, D(0), Land, D(0), Le, Sp, F.Id("p"), Land, Sp, F.Id("p"), Le, Sp, D(1),
                Slash, D(2), Implies, Exists, Sp, F.Id("d"), InMacro, Mathbb, Grp(F.Id("N")), Comma, Bar,
                F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Bar, Le, D(8), F.Id("d"), Plus, D(2),
                Land, Sp, F.Id("M"), Open, F.Id("W"), Open, F.Id("base"), Comma, F.Id("p"), Close, Comma,
                F.Id("F"), Open, F.Id("S"), Comma, F.Id("t"), Close, Close, Le, Open, D(1), Minus,
                F.Id("p"), Close, Caret, F.Id("d"), Land, Open, Open, Forall, Sp, F.Id("x"), InMacro, Sp,
                F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Comma, F.Id("base"), Open, F.Id("I"),
                Open, F.Id("x"), Close, Close, Neq, Sp, F.Id("base"), Open, F.Id("I"), Open, F.Id("t"),
                Minus, F.Id("x"), Close, Close, Close, Implies, Sp, F.Id("M"), Open, F.Id("W"), Open,
                F.Id("base"), Comma, F.Id("p"), Close, Comma, F.Id("F"), Open, F.Id("S"), Comma, F.Id("t"),
                Close, Close, Le, Open, D(2), F.Id("p"), Close, Caret, F.Id("d"), Close),
                "The same d counts disjoint inverse-class pairs from exists_pair_packing. Equal colors on independent pairs have total mass at most one minus p per pair, and at most twice p if the starting colors are opposite."),
            Node("baselineColor", "Set membership baseline", DescribeRole.Definition,
                Seq(
                F.Id("B"), Open, F.Id("T"), Comma, F.Id("i"), Close, Eq, Operatorname, Grp(F.Id("if")),
                Open, Operatorname, Grp(F.Id("val")), Open, F.Id("i"), Close, InMacro, Sp, F.Id("T"),
                Comma, D(1), Comma, D(0), Close),
                "The residue of i.val is taken in ZMod n."),
            Node("complement_baseline_opposite", "Complementing shifts separate baseline colors", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("x"), InMacro, Sp, F.Id("T"), Comma, Minus, F.Id("x"), InMacro, Sp,
                F.Id("T"), Close, Land, Sp, F.Id("Q"), Open, F.Id("T"), Comma, F.Id("t"), Close, Eq,
                F.Id("U"), Setminus, Sp, F.Id("T"), Implies, Sp, F.Id("B"), Open, F.Id("T"), Comma,
                F.Id("I"), Open, F.Id("x"), Close, Close, Neq, Sp, F.Id("B"), Open, F.Id("T"), Comma,
                F.Id("I"), Open, F.Id("t"), Minus, F.Id("x"), Close, Close),
                "The symmetric baseline has a single color on each inverse class. A complementing shift takes the first generator to a residue of opposite membership after negation."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
