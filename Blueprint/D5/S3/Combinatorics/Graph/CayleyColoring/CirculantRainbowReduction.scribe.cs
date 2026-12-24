using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A canonical coordinate for each inverse class reduces the original edge-coloring predicate to a two-generator test for every missing displacement.",
        H("Rainbow coloring of cyclic shifts"),
        Blocks(
            Paragraph(Text("Let n be positive, x,y,t belong to ZMod n, and S be a finite subset of ZMod n. Each residue uses its least nonnegative integer representative, denoted val. R is representations from CirculantRainbowPairs. The symbol i denotes signIndex.")),
            Node("signIndex", "Canonical inverse-class coordinate", DescribeRole.Definition,
                Seq(
                F.Id("i"), Open, F.Id("x"), Close, Eq, Min, Open, Operatorname, Grp(F.Id("val")), Open,
                F.Id("x"), Close, Comma, Operatorname, Grp(F.Id("val")), Open, Minus, F.Id("x"), Close,
                Close, InMacro, Operatorname, Grp(F.Id("Fin")), Open, F.Id("n"), Close),
                "The chosen coordinate is a member of Fin n because both representative values are less than n."),
            Node("signIndex_neg", "Negation invariance", DescribeRole.Theorem,
                Seq(
                F.Id("i"), Open, Minus, F.Id("x"), Close, Eq, F.Id("i"), Open, F.Id("x"), Close),
                "Taking the negative interchanges the two inputs of the minimum."),
            Node("signIndex_eq_iff", "Exact inverse classes", DescribeRole.Theorem,
                Seq(
                F.Id("i"), Open, F.Id("x"), Close, Eq, F.Id("i"), Open, F.Id("y"), Close, Iff, Sp,
                F.Id("x"), Eq, F.Id("y"), Lor, Sp, F.Id("x"), Eq, Minus, F.Id("y")),
                "Equality of the chosen residue values gives either equality or inverse equality using injectivity of ZMod.val."),
            Node("generatorBasedRC2_iff_shift_coloring", "Equivalent missing-shift test", DescribeRole.Theorem,
                Seq(
                Neg, Open, D(0), InMacro, Sp, F.Id("S"), Close, Land, Open, Forall, Sp, F.Id("x"), InMacro,
                Sp, F.Id("S"), Comma, Minus, F.Id("x"), InMacro, Sp, F.Id("S"), Close, Implies, Sp, Open,
                Operatorname, Grp(F.Id("GeneratorBasedRC2")), Open, F.Id("S"), Close, Iff, Sp, Exists, Sp,
                F.Id("k"), Colon, Operatorname, Grp(F.Id("Fin")), Open, F.Id("n"), Close, To, Operatorname,
                Grp(F.Id("Fin")), Open, D(2), Close, Comma, Forall, Sp, F.Id("t"), InMacro, Operatorname,
                Grp(F.Id("ZMod")), Open, F.Id("n"), Close, Comma, F.Id("t"), Neq, Sp, D(0), Implies, Sp,
                Neg, Open, F.Id("t"), InMacro, Sp, F.Id("S"), Close, Implies, Exists, Sp, F.Id("x"),
                InMacro, Sp, F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Comma, F.Id("k"), Open,
                F.Id("i"), Open, F.Id("x"), Close, Close, Neq, Sp, F.Id("k"), Open, F.Id("i"), Open,
                F.Id("t"), Minus, F.Id("x"), Close, Close, Close),
                "The frozen original predicate requires a symmetric edge coloring, a constant color on generator translates and a two-edge rainbow route for distinct nonadjacent endpoints. Translation reduces the route from u to v to displacement v minus u. The forward direction reads colors at zero, and the reverse direction colors by the inverse class of the edge difference."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
