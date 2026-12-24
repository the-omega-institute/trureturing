using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicQutritPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The calibrated cyclic Pauli map has a closed signed positivity interval with a qutrit reference.",
        H("Signed cyclic qutrit amplification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-cyclic-qutrit-interval"),
                DeclarationHandle.Create(Owner + "cyclic_qutrit_amplification_signed_iff"),
                H("The exact signed positivity interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the orientation fixed to true, qutrit amplification preserves every positive semidefinite input " +
                    "exactly for scales from (√2 − 2)/4 through (7 − √33)/8, inclusive. " +
                    "The sign of the scale selects the corresponding ray cutoff. " +
                    "At each endpoint a Frobenius-unit test of rank exactly three has zero normalized Choi pairing."))),
                DescribeRole.Theorem))));
}
