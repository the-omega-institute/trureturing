using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPActualFaceOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The corrected face-order angle bound",
        H("The corrected face-order angle bound"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-actual-owner-full-turn"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder.true_owner_full_turn"),
                H("Each original owner upper face has a strict full turn in cofactor coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two diagonal cofactors of the vertex Gram matrix use the two adjacent faces through the target edge. Accordingly the four incident slots are grouped by third vertex, not by target endpoint. The original winding rows and signed corner comparisons, now in this order, supply a lower bound for twelve sectors; all other sectors add nonnegative arccos contributions. The statement concerns the fixed 160-tetrahedron shared-owner carrier. It neither assembles a hyperbolic metric nor solves general CFMP."))),
                DescribeRole.Theorem))));
}
