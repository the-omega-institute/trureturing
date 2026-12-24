using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicPositiveQutritPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive ray has a sharp rank-three normalized Choi floor in the calibrated orientation.",
        H("Positive-ray cyclic qutrit floor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-cyclic-qutrit-choi-floor"),
                DeclarationHandle.Create(Owner + "positive_normalizedChoi_rank_three_floor"),
                H("The sharp pairing bound on the positive ray"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At scale u ≥ 0 in orientation true, the normalized Choi pairing of a test of rank at most three " +
                    "is bounded below by its squared Frobenius norm times (1 − 4uα)/16, where α = (7 + √33)/8. " +
                    "Compressing to the right support gives the bound, and a Frobenius-unit test of rank exactly three attains it."))),
                DescribeRole.Theorem))));
}
