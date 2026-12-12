using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class SeamVolumeTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical Gram volume across projective seams",
        H("Physical Gram volume across projective seams"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-chart-cocycle"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.project_comp"),
                H("Actual projective overlap maps compose whenever the denominators permit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The affine lift fixes mass one. After a linear seam map every coordinate is divided by the same mass. The next normalization cancels the previous denominator exactly, which gives the projective cocycle and the inverse-chart action."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-volume-measure-transport"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.map_overlap_volume"),
                H("Projective seams preserve the complete physical overlap measure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fourth-power absolute Jacobian and the squared timelike Gram denominator cancel inside the Euclidean change-of-variables theorem. Applying this to the preimage of an arbitrary Borel test set proves an equality of measures, not just equality of the total overlap mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-measurable-atlas-unique-measure"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.glue_measurable_atlas"),
                H("Compatible local measures determine one global atlas measure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proof refines a countable measurable atlas by assigning each point to its least numbered chart, then sums the corresponding restrictions. Overlap compatibility proves that this measure restricts correctly to every original chart. Uniqueness makes the result independent of the enumeration.")),
                    Paragraph(Text("The theorem assumes a measurable atlas and appropriate transition Jacobians. It does not construct the carrier's geometric charts around edge or corner returns and does not settle CFMP."))), DescribeRole.Theorem))));
}
