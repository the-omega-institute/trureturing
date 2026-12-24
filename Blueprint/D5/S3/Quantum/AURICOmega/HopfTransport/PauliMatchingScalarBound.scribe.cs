using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliMatchingScalarBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The matching-cut quadratic has an attained radical bound.",
        H("Sharp scalar bound for Pauli matching cuts"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-pauli-matching-scalar"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingScalarBound.sharp_matching_scalar"),
                H("The attained quadratic bound on the ellipse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real profile (a, b, c) with b² + 2c² ≤ 1, the gain "
                        + "3(-4a² + 2c(a + b))/4 is at most 3(1 + √129)/64. "
                        + "A nonnegative profile reaches that value with b² + 2c² = 1 "
                        + "and 3a² ≤ 1.")),
                    Paragraph(Text(
                        "Completing the square first fixes the initial coordinate at one fourth "
                        + "of the third. A second square identifies the remaining ratio. "
                        + "Normalizing the last two coordinates then supplies the attaining profile."))),
                DescribeRole.Theorem)),
        []));
}
