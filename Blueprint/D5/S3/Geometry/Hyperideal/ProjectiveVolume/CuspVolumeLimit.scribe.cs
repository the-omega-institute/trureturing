using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CuspVolumeLimitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform cusp tails and exact canonical collar volume",
        H("Uniform cusp tails and exact canonical collar volume"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-projective-ideal-edge-tail-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspVolumeLimit.physical_margin"),
                H("The physical polar cuts force a uniform near-cusp timelike margin"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two polar rows corresponding to the nearby ideal midpoint constrain the difference of its two principal barycentric coordinates. The negative of the signed Gram quadratic is at least the transverse sum plus one quarter of the edge's own small Gram gap. No comparability among distinct edge gaps is required."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-ideal-cusp-transverse-majorant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspVolumeLimit.transverse_majorant"),
                H("Shrinking transverse width controls the inverse-square density uniformly"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The near-cusp width and affine Jacobian yield a uniform integrable radial majorant. The actual domain integration, limiting ideal octahedron identification and quotient assembly remain written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-canonical-fermi-collar-sector-volume"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspVolumeLimit.canonical_collar_volume"),
                H("The canonical Fermi sector has an exact radial volume integral"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the radial variable sinh r the Fermi density is linear. The canonical radius relation fixes the exact integrated volume without replacing the angle or edge length by a numerical approximation."))), DescribeRole.Theorem))));
}
