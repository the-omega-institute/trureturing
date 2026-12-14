using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class Problem91Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.";
    private const string Slug = "khamseh-safareh-balanced-double-star-minimum";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/khamsehsafareh2026doublestars");
    private static readonly Formula LeafCounts = F.Id("avoidingLeafCounts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least positive balanced leaf count admitting an avoiding three-coloring.",
        H("The minimum in Khamseh–Safareh Problem 9.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("balanced-double-star-avoiding-leaf-counts"),
                DeclarationHandle.Create(Owner + "avoidingLeafCounts"), H("Positive leaf counts"),
                StatementSource.FromAuthor(Disp(Seq(LeafCounts, Sp, Eq, Sp, Admissible()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a positive leaf count a, the host has 2a+2 vertices. "
                    + "A color-omitting copy there necessarily spans the host. "
                    + "An avoiding coloring therefore makes the Ramsey number exceed the host order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("balanced-double-star-least-avoiding-leaf-count"),
                DeclarationHandle.Create(Owner + "result"), H("The least count is six"),
                StatementSource.FromAuthor(Disp(Call("IsLeast", LeafCounts, D(6)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The fourteen-vertex coloring supplies membership at six. "
                    + "For each positive count from one through five, every coloring has an "
                    + "ordinary spanning copy using at most two colors."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion"))
        ]));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Admissible()
    {
        var a = F.Id("a");
        var chi = F.Id("chi");
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("chi"),
            Call("Coloring", a), Seq(Neg, Sp, Call("HasSpanningCopy", chi)));
        return Seq(Left, OpenBrace, a, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid, Sp,
            D(1), Sp, Leq, Sp, a, Sp, Land, Sp, exists, Right, CloseBrace);
    }
}
