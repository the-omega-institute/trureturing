using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class MiraAlbanesMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMatchings/miraalbanes2026matchingmatrices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The uniform equation (13) determinant average at s equal to the imaginary unit has only real zeros for every finite simple graph.",
        H("Mira–Albanés Conjecture 6.6"),
        Blocks(
            Describe.Lean(DescribeId.Create("mira-albanes-conjecture-six-six"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Real zeros of the averaged matching determinant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Use the monic fixed-degree all-map averages on successively larger label sets. Their evaluations converge to the equation (13) average over bijective labels. The fixed-degree lower bound passes to the pointwise limit and excludes every complex zero with nonzero imaginary part. The argument covers disconnected graphs directly. On the empty vertex type the average is one."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mira-albanes-matching-conjecture-6-6"),
                    ResolutionKind.Proved)))));
}
