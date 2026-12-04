using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class RealCopyBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower thresholds for arbitrary real hosts.",
        H("Lower thresholds for arbitrary real hosts"),
        Blocks(
            Describe.Lean(DescribeId.Create("vertices-eq-product"),
                DeclarationHandle.Create(Module + ".vertices_eq_product"),
                H("The product vertex set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The template is exactly the Cartesian product of the three chain triangles, with each pair in its own planar factor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("threshold-le-host"),
                DeclarationHandle.Create(Module + ".threshold_le_host"),
                H("Necessary host size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a finite real host contains at least m fitting parameter pairs for m at most seven, its cardinality is at least the m-th threshold. Choose m distinct pairs. In a single scale group the pairwise shear sends the chain triangle to the unit coordinate triangle and the product shadow bound applies. The scale-group inequality extends this bound to arbitrary positive scales."))),
                DescribeRole.Theorem))));
}
