using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowPairsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic shift has many two-step representations at high density and admits a packing of disjoint inverse-class supports.",
        H("Packing two-generator representations"),
        Blocks(
            Paragraph(Text("Throughout, n is a positive natural number, S is a finite subset of ZMod n, and t and x belong to ZMod n. R and P denote representations and pairSupport from this module. Cardinality bars denote finite cardinality.")),
            Node("representations", "Ordered representations", DescribeRole.Definition,
                Seq(
                F.Id("x"), Sp, InMacro, Sp, F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Sp, Iff,
                Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("S"), Sp, Land, Sp, F.Id("t"), Minus, F.Id("x"), Sp,
                InMacro, Sp, F.Id("S")),
                "R records the possible first generators in a two-step walk of displacement t."),
            Node("pairSupport", "Inverse-class support", DescribeRole.Definition,
                Seq(
                F.Id("P"), Open, F.Id("t"), Comma, F.Id("x"), Close, Eq, Operatorname, Grp(F.Id("set")),
                Open, F.Id("x"), Comma, Minus, F.Id("x"), Comma, F.Id("t"), Minus, F.Id("x"), Comma, Minus,
                Open, F.Id("t"), Minus, F.Id("x"), Close, Close),
                "The set consists of the two generators and their negatives, with repetitions removed."),
            Node("card_representations_lower", "Density lower bound", DescribeRole.Theorem,
                Seq(
                D(2), Bar, F.Id("S"), Bar, Sp, Le, Sp, F.Id("n"), Plus, Bar, F.Id("R"), Open, F.Id("S"),
                Comma, F.Id("t"), Close, Bar),
                "The intersection of S and its reflected translate has cardinality at least twice the size of S minus the group order."),
            Node("exists_pair_packing", "Disjoint support packing", DescribeRole.Theorem,
                Seq(
                F.Id("t"), Neq, Sp, D(0), Implies, Sp, Exists, Sp, F.Id("M"), Subseteq, Sp, F.Id("R"),
                Open, F.Id("S"), Comma, F.Id("t"), Close, Comma, Sp, Open, Forall, Sp, F.Id("x"), InMacro,
                Sp, F.Id("M"), Comma, Sp, F.Id("x"), Neq, Sp, F.Id("t"), Minus, F.Id("x"), Land, Sp,
                F.Id("x"), Neq, Sp, Minus, Open, F.Id("t"), Minus, F.Id("x"), Close, Close, Land, Sp, Open,
                Forall, Sp, F.Id("x"), Comma, F.Id("y"), InMacro, Sp, F.Id("M"), Comma, Sp, F.Id("x"), Neq,
                Sp, F.Id("y"), Implies, Sp, F.Id("P"), Open, F.Id("t"), Comma, F.Id("x"), Close,
                Operatorname, Grp(F.Id("inter")), Sp, F.Id("P"), Open, F.Id("t"), Comma, F.Id("y"), Close,
                Eq, Emptyset, Close, Land, Sp, Bar, F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close,
                Bar, Le, Sp, D(8), Bar, F.Id("M"), Bar, Plus, D(2)),
                "At most two first generators solve twice x equals t in a finite cyclic group. A greedy packing of the other support sets loses at most eight first generators per selected pair. This is the cyclic-group input for the failure-mass bounds."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
