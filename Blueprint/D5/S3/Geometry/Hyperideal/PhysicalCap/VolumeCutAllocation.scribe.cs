using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class VolumeCutAllocationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp two-sided weighted cutoff allocation",
        H("Sharp two-sided weighted cutoff allocation"), Blocks(
            Describe.Lean(DescribeId.Create("volume-cut-exact-budget"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/VolumeCutAllocation.least_exact_budget"),
                H("Three scalar obstructions give the exact least feasible budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After normalizing the two peripheral period ratios, the admissible squared scales lie in explicit intervals. Their positive weighted total runs through the entire interval between the two endpoint totals by a common affine interpolation. The maximum of the largest aspect and the two reciprocal target-volume bounds is therefore attained and optimal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("volume-cut-four-ratio-normalization"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/VolumeCutAllocation.four_ratio_square"),
                H("The four squared period comparisons reduce to two normalized terms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize using the smaller and larger of the exact ratio and one. The two-sided ratio formula remains valid when the normalized orientation reverses near a large-radius cut."))), DescribeRole.Theorem))));
}
