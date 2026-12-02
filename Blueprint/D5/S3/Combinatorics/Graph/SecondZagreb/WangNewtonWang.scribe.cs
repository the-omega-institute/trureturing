using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SecondZagreb;

internal sealed class WangNewtonWangDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/wangnewtonwang2026secondzagreb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Wang–Newton–Wang Conjecture 6.1.", H("Wang–Newton–Wang Conjecture 6.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("conjecture-six-one"), DeclarationHandle.Create(Owner + "ConjectureSixOne"),
                H("The eventual uniqueness conjecture"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every natural q ≥ 3 there is a threshold N ≥ q + 2 such that for every n ≥ N, the balanced book is connected and has cyclomatic number q. Each connected simple graph of order n and cyclomatic number q has at most the balanced radius, and a tying graph is isomorphic to the balanced book."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unique-maximizer"), DeclarationHandle.Create(Owner + "balancedHubGraph_unique_maximizer"),
                H("An explicit threshold for unique maximization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural q and n with q ≥ 3 and n ≥ 10¹⁴(q + 1)², the balanced book has n vertices, is connected, and has cyclomatic number q. Every connected simple graph of order n and cyclomatic number q has second Zagreb spectral radius at most the balanced value. Equality holds if and only if the graph is isomorphic to the balanced book. Taking N = 10¹⁴(q + 1)² gives the existential threshold in Conjecture 6.1.")),
                    Paragraph(Text("The determinant comparison uses the polynomial in equation (3.2) and the method of Lemmas 3.1 and 3.2. The strict comparison applies for q ≥ 3 under the bound above."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wang-newton-wang-2026-second-zagreb"),
                    ResolutionKind.Proved)))));
}
