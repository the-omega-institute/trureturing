using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class InverseCompatibilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three labelled syndrome moments determine the exact set of compatible signed logical parameters.",
        H("Inverse compatibility for three-qubit repetition"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("compatible-iff-inverse-cases"),
                DeclarationHandle.Create(Module + "compatible_iff_inverseCases"),
                H("Exact joint inverse for biases and signed sines"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Observer/wagner2022syndromemoments")),
                Blocks(
                    Paragraph(Text(
                        "Write mᵢⱼ = xᵢxⱼ for labelled pair moments, with 0 ≤ xᵢ ≤ 1. "
                        + "The logical bias is τ = (x₁ + x₂ + x₃ − x₁x₂x₃)/2. "
                        + "The signed coherence satisfies 4κ = −y₁y₂y₃ with yᵢ² = 1 − xᵢ².")),
                    Paragraph(Text(
                        "If all three moments are positive, the unique biases are "
                        + "xᵢ = √(mᵢⱼmᵢₖ/mⱼₖ). Each must be at most one. Their bias formula "
                        + "fixes τ and 16κ² = (1 − x₁²)(1 − x₂²)(1 − x₃²).")),
                    Paragraph(Text(
                        "If exactly one moment a is positive, it must be at most one. "
                        + "The third bias vanishes, and the other two are roots "
                        + "τ ± √(τ² − a). The roots are real and lie in [0,1] exactly when "
                        + "√a ≤ τ ≤ (1 + a)/2. The exact joint condition is "
                        + "16κ² + 4τ² = (1 + a)². The same interval and equation with a = 0 "
                        + "cover all three zero moments. Negative moments and exactly two "
                        + "positive moments with the third zero are infeasible.")),
                    Paragraph(Text(
                        "For any admitted pair (τ,κ), use the reconstructed biases "
                        + "and square roots of 1 − xᵢ² for the sine magnitudes. "
                        + "Choosing the sign of one sine realizes the required product. "
                        + "If any magnitude vanishes, κ is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decoded-round-iff-inverse-cases"),
                DeclarationHandle.Create(Module + "decoded_round_iff_inverseCases"),
                H("Joint attainment by one ideal repetition-code round"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/iverson2020logicalcoherence"),
                    LibraryNoteRef.Create("D5/L/Observer/wagner2022syndromemoments")),
                Blocks(
                    Paragraph(Text(
                        "Each independent site rotation uses exp(−iθᵢX/2) with "
                        + "−π/2 ≤ θᵢ ≤ π/2. The codewords in each orthogonal syndrome "
                        + "pair differ by the all-qubit flip. Minimum-weight recovery "
                        + "therefore gives aᵣI + bᵣX on the logical qubit. "
                        + "The orthogonal syndrome decoder removes cross-syndrome blocks.")),
                    Paragraph(Text(
                        "The product bᵣ conjugate(aᵣ) is i times the product of all "
                        + "half-angle cosines and sines at weight zero and −i times that "
                        + "product at each weight one. This gives the unconditional term "
                        + "iκ[X,ρ] with κ = −sin(θ₁)sin(θ₂)sin(θ₃)/4. "
                        + "The identity and flip weights are (1 + τ)/2 and (1 − τ)/2.")),
                    Paragraph(Text(
                        "The syndrome weights are the sums of the two squared amplitudes. "
                        + "Their labelled parity moments are the products of the corresponding cosines. "
                        + "Taking θᵢ = ± arccos(xᵢ), with the signs chosen from the signed sines, "
                        + "attains the three moments and the unconditional channel in the same round."))),
                DescribeRole.Theorem))));
}
