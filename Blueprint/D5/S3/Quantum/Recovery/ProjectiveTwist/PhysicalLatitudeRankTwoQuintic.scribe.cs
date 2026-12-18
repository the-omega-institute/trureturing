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
                Blocks(Paragraph(Text("Exact Horner tail estimates certify the high block and cleared Schur complement. The producer uses the original physical witness formulas. Complex chart attachment and general RT are not claimed as this endpoint."))), DescribeRole.Theorem))));
}
