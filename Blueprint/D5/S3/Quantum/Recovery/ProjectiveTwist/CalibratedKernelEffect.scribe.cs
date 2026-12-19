using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class CalibratedKernelEffectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact fixed-source reconstruction of a calibrated recovery effect",
        H("Exact fixed-source reconstruction of a calibrated recovery effect"), Blocks(
            Describe.Lean(DescribeId.Create("strict-calibrated-kernel-effect"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.physical_tester_reconstruction"),
                H("The rank-one tester is reconstructed from the signed slack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The stationary score differentiates target minus the source-product readout. The off-diagonal kernel coefficient consequently has a negative reciprocal sign. The row sum and the annihilation of the unit-phase direction determine both the positive scalar and every entry of the effect. The effect bounds remain explicit; this is not a claim that a recovery candidate passes."))), DescribeRole.Theorem))));
}
