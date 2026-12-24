using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCycleToleranceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact uniform calibration gives a sharp error tolerance for cyclic Pauli readouts.",
        H("The sharp tolerance for a uniform cyclic record"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-uniform-cycle-error-tolerance"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleTolerance.uniform_cycle_tolerance"),
                H("The least attained common tolerance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix either directed cycle and take all three laws to be uniform. Each measured "
                        + "readout lies between minus one and one. The assessed tolerance is the least "
                        + "number for which some nonnegative joint table realizes all three uniform "
                        + "laws and some cyclic readout within that absolute error at every coordinate.")),
                    Paragraph(Text(
                        "For each of the four sign triples with product one, compute one plus its "
                        + "dot product with the measured triple. The least tolerance equals one third "
                        + "of the negated minimum, truncated at zero. This minimum is attained. The "
                        + "triple (1, 1, −1) has tolerance two thirds, attained at (1/3, 1/3, −1/3).")),
                    Paragraph(Text(
                        "Each of the four blocks in the signed reconstruction sees all four sign "
                        + "patterns. The block minimum criterion therefore reduces to these four "
                        + "inequalities. For readouts in the cube, any two inequality slacks have "
                        + "nonnegative sum. When one is violated, the correction along its signed "
                        + "normal reaches equality and keeps the other three slacks nonnegative. "
                        + "The violated inequality itself bounds the error of every correction."))),
                DescribeRole.Theorem)),
        []));
}
