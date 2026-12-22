using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class OddCompleteProductDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/kamatkola2026avddirect");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The necessary palette size for the direct product of two odd complete graphs is attained.",
        H("Exact AVD total palette for odd complete products"),
        Blocks(
            Describe.Lean(DescribeId.Create("complete-product"),
                DeclarationHandle.Create(Owner + "completeProduct"),
                H("Complete graph direct product"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two vertices in the product are adjacent exactly when they differ in " +
                    "both coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("avd-odd-complete-product-iff"),
                DeclarationHandle.Create(Owner + "avd_odd_complete_product_iff"),
                H("Sharp palette threshold"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For positive odd orders m and n, an adjacent-vertex-distinguishing " +
                    "total coloring with k colors exists exactly when k is at least one if either order " +
                    "is one, and at least (m−1)(n−1)+2 otherwise. The non-singleton lower bound follows " +
                    "from two adjacent vertices of equal degree. For the upper bound the factors may be " +
                    "swapped to place an order of at least five in the columns. The three-by-three product " +
                    "uses its separately verified six-color construction. This answers the odd complete-factor " +
                    "question in Section 4, page 7 of Kamat and Kola."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kamat-kola-2026-odd-complete-direct-product"),
                    ResolutionKind.Proved)))));
}
