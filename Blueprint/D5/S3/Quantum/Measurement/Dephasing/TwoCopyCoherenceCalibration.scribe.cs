using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class TwoCopyCoherenceCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The phase-average comparison fixes the sharp uniform error of a binary purity-loss readout.",
        H("Calibration of a two-copy purity-loss readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-copy-binary-calibration"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/TwoCopyCoherenceCalibration.feasible_error_iff"),
                H("Sharp binary error under the phase-average comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("This theorem starts with real-valued population and coherence functions, a finite family of flat calibration inputs, and one mixed input. The average flat click probability is constrained by twice the mixed click probability. For a two-copy quantum effect, this comparison comes from the positive operator bound on the finite phase average.")),
                    Paragraph(Text("Each flat test has the maximum target value and the mixed test has target zero. A uniform error bound then limits the flat click probability from below and the mixed click probability from above. The two limits force an error of at least one third of the maximum target value.")),
                    Paragraph(Text("The response equal to one third of the gain times the sum of the population and coherence functions attains the bound. On two independently prepared copies this response is the mean of the symmetric off-diagonal projection scaled by two thirds of the gain.")),
                    Paragraph(Text("The independent matrix replay checks this operator realization and a signed readout of the same purity loss. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1843"))),
                DescribeRole.Theorem)), []));
}
