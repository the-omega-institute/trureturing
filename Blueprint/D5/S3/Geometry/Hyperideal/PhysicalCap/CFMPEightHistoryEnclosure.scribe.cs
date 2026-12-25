using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPEightHistoryEnclosureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual physical eight-step history enclosure", H("Finite exact history intervals and slopes"), Blocks(
            Describe.Lean(DescribeId.Create("actual-prefix-enclosure"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEightHistoryEnclosure.actual_prefix_enclosure"),
                H("Exact interval containment of actual Gram-zero collar histories"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected hyperideal Gram formulas, physical positive length range, and outward collar displacement at most one millionth yield exact rational intervals for every binary wide or narrow history of at most eight steps. The certificate uses all prefix endpoints, not a surrogate symbolic dynamics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-leaf-boundary-slopes"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEightHistoryEnclosure.actual_leaf_boundary_slopes"),
                H("Strict actual Gram-zero boundary slope bounds by final history"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the 256 eight-step history intervals supplies strict rational bounds on the two actual Gram-zero boundary slope expressions. The coefficient transfer uses the actual positive-length Gram roots. The larger weighted route certificate, smooth positive-error continuation and infinite-tree fifth-power summability are separate written mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-leaf-boundary-lower-slopes"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEightHistoryEnclosure.actual_leaf_boundary_lower_slopes"),
                H("Strict signed actual boundary slope lower magnitudes by final history"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Using the very same 256 exact depth-eight physical history intervals, lower root brackets at the upper endpoint give strictly positive rational lower bounds on the positive wide and negative narrow Gram-zero boundary slope expressions. This supplies the local geometric input for the separate written weighted lower branch and divergence proof. No infinite-tree divergence or topological-cover claim is made by this finite result."))), DescribeRole.Theorem))));
}
