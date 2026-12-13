using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicNegativeQutritPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The negative ray has a sharp rank-three normalized Choi floor in either calibrated orientation.",
        H("Negative-ray cyclic qutrit floor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("negative-cyclic-qutrit-choi-floor"),
                DeclarationHandle.Create(Owner + "negative_normalizedChoi_rank_three_floor"),
                H("The sharp pairing bound on the negative ray"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At scale −u with u ≥ 0, the normalized Choi pairing of a test of rank at most three " +
                    "is bounded below by its squared Frobenius norm times (1 − 4uα)/16, where α = 1 + √2/2. " +
                    "A test supported on the singlet, a circular triplet line and the remaining triplet axis achieves the bound " +
                    "after unitary transport and Frobenius normalization. The resulting test has rank exactly three."))),
                DescribeRole.Theorem))));
}
