using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalLatitudeRankTwoQuinticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coefficient-four quintic witness in the original latitude chart",
        H("Coefficient-four quintic witness in the original latitude chart"), Blocks(
            Describe.Lean(DescribeId.Create("rt-literal-calibrated-quintic-four"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoQuintic.literal_calibrated_matrix_psd_four"),
                H("The literal phased quadratic form is positive with quintic coefficient four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact Horner tail estimates certify the high block and cleared Schur complement. The producer uses the original physical witness formulas. Complex chart attachment and general RT are not claimed as this endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-literal-calibrated-quintic-site-mass"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoQuintic.actual_unit_site_mass"),
                H("Exact equal raw mass at all four half-twisted sites"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit real and imaginary site coordinates satisfy the same mass Q using the phase-weighted lag-one identity and r squared equal to one half. The native endpoint is the real scalar normalization adapter, not a full complex matrix transport theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-literal-calibrated-quintic-closed"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoQuintic.literal_calibrated_witness_closed"),
                H("Closed-interval positive mass, equal raw site mass and calibrated positivity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every latitude parameter in the certified closed interval, the explicit real phased chart has positive mass, equal raw mass at every half-twisted site and a positive semidefinite four-coordinate calibrated form. The endpoint at zero and the positive interval have distinct exact certificates; complex chart attachment and unrestricted recovery are not claimed."))), DescribeRole.Theorem))));
}
