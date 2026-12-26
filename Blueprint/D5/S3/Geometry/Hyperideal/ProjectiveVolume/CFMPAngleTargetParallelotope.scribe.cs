using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPAngleTargetParallelotopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent angle targets from a preconditioned shared-length Jacobian",
        H("Independent angle targets from a preconditioned shared-length Jacobian"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-angle-parallelotope-row-operator-bound"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.row_norm_bound"),
                H("The absolute row sum bounds the operator on the coordinate max norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A matrix row acts as a scalar derivative. Summing the absolute coefficient bounds leaves the individual row budgets intact."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-angle-parallelotope-coordinate-target-budget"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_box_row_bound"),
                H("Independent target widths yield a coordinatewise support bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The preconditioned offset on each row is controlled by the absolute row with each entry weighted by the corresponding original target width."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-angle-parallelotope-target-range"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_range_parallelotope"),
                H("A rowwise contractive Newton map realizes a parallelotope of target angles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coordinatewise derivative and displacement budgets make a preconditioned Newton residual a self-map and contraction on the closed coordinate ball. Lean proves existence and uniqueness there. The separate exact outward interval computation supplies geometric hypotheses for the fixed 160-cell carrier; the attachment is not an end-to-end Lean result."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-angle-parallelotope-inverse-stability"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.inverse_stability"),
                H("Inverse stability is measured in the preconditioned target norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtracting the two Newton residuals gives an inverse error bound in the actual preconditioned target difference. The independent geometric replay certifies all 25 target widths of 7/10000 radians or eight high-degree widths of 3/25 radians with the other 17 widths of 1/4000 radians; it does not settle general CFMP."))), DescribeRole.Theorem))));
}
