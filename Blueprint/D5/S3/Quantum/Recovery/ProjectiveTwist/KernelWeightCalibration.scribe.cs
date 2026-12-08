using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class KernelWeightCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel-mass calibration for the physical recovery norming rows",
        H("Exact kernel-mass calibration for the physical recovery norming rows"), Blocks(
            Describe.Lean(DescribeId.Create("physical-kernel-mass-calibration"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration.physical_kernel_mass_calibration"),
                H("One signed mass vector determines the multiplier and all norming weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Contract the actual product Gram null vector one row at a time using the signed slack. The coherent phase gauge identifies the retained physical rows; the final normalized mass formulas contain no explicit phases. This does not lift an arbitrary Gram pair to the shared-source tensor factorization or supply the remaining tester positivity conditions."))), DescribeRole.Theorem))));
}
