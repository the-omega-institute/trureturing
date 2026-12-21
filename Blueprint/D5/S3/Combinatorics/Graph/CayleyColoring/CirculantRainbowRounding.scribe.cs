using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowRoundingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Selecting whole cosets by strict majority yields a periodic set with a quantified edit cost.",
        H("Rounding a set to subgroup cosets"),
        Blocks(
            Paragraph(Text("Let n be positive, S,T be finite subsets of ZMod n, H an additive subgroup of ZMod n and x,a,b group elements. Q and L are translate and shiftLoss. The count N, rounded set B and edit distance E abbreviate cosetCount, majority and editCount.")),
            Node("cosetCount", "Coset count", DescribeRole.Definition,
                Seq(
                F.Id("N"), Open, F.Id("S"), Comma, F.Id("H"), Comma, F.Id("x"), Close, Eq, Bar,
                Operatorname, Grp(F.Id("filter")), Open, F.Id("b"), InMacro, Sp, F.Id("H"), Comma,
                F.Id("x"), Plus, F.Id("b"), InMacro, Sp, F.Id("S"), Close, Bar),
                "The cardinality is the number of subgroup elements b whose translate by x belongs to S."),
            Node("majority", "Strict coset majority", DescribeRole.Definition,
                Seq(
                F.Id("x"), InMacro, Sp, F.Id("B"), Open, F.Id("S"), Comma, F.Id("H"), Close, Iff, Sp, Bar,
                F.Id("H"), Bar, Lt, D(2), F.Id("N"), Open, F.Id("S"), Comma, F.Id("H"), Comma, F.Id("x"),
                Close),
                "Cosets with exactly half their elements in S are omitted."),
            Node("majority_invariant", "Periodicity and negation closure", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("x"), InMacro, Sp, F.Id("S"), Comma, Minus, F.Id("x"), InMacro, Sp,
                F.Id("S"), Close, Implies, Open, Forall, Sp, F.Id("a"), InMacro, Sp, F.Id("H"), Comma,
                F.Id("Q"), Open, F.Id("B"), Open, F.Id("S"), Comma, F.Id("H"), Close, Comma, F.Id("a"),
                Close, Eq, F.Id("B"), Open, F.Id("S"), Comma, F.Id("H"), Close, Close, Land, Open, Forall,
                Sp, F.Id("x"), InMacro, Sp, F.Id("B"), Open, F.Id("S"), Comma, F.Id("H"), Close, Comma,
                Minus, F.Id("x"), InMacro, Sp, F.Id("B"), Open, F.Id("S"), Comma, F.Id("H"), Close, Close),
                "The coset counts are constant on subgroup cosets and invariant under negation for symmetric S."),
            Node("editCount", "Edit count", DescribeRole.Definition,
                Seq(
                F.Id("E"), Open, F.Id("S"), Comma, F.Id("T"), Close, Eq, Bar, F.Id("S"), Setminus, Sp,
                F.Id("T"), Bar, Plus, Bar, F.Id("T"), Setminus, Sp, F.Id("S"), Bar),
                "This counts the symmetric difference of the two finite sets."),
            Node("majority_edit_bound", "Average translation loss bounds edits", DescribeRole.Theorem,
                Seq(
                Bar, F.Id("H"), Bar, F.Id("E"), Open, F.Id("S"), Comma, F.Id("B"), Open, F.Id("S"), Comma,
                F.Id("H"), Close, Close, Le, Sp, D(2), Sum, Underscore,
                Grp(F.Id("b"), InMacro, Sp, F.Id("H")), Sp, F.Id("L"), Open, F.Id("S"), Comma, Minus,
                F.Id("b"), Close),
                "Every point that differs from its coset majority disagrees with at least half of its subgroup translates. Count these disagreements over all points and all subgroup elements."),
            Node("card_dvd_of_invariant", "Cardinality of a periodic set", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("a"), InMacro, Sp, F.Id("H"), Comma, F.Id("Q"), Open, F.Id("T"),
                Comma, F.Id("a"), Close, Eq, F.Id("T"), Close, Implies, Sp, Bar, F.Id("H"), Bar, Mid, Sp,
                Bar, F.Id("T"), Bar),
                "An invariant finite set is a union of entire cosets of H, each of size Nat.card H."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
