using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class OddRoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/OddRound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite tensor rotation and minimum-weight recovery give the signed odd-length logical channel.",
        H("Odd repetition decoding"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("complementary-syndrome-recovery"),
                DeclarationHandle.Create(Module + "complementary_syndrome_recovery"),
                H("Complementary syndromes and corrected tensor entries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/iverson2020logicalcoherence")),
                Blocks(
                    Paragraph(Text(
                        "A word is the set of its one bits. Equal adjacent checks fix every subsequent bit "
                        + "once the first bit is chosen, so each fiber consists of a word and its complement. "
                        + "At odd length exactly one has weight at most r. Its frame sends logical zero "
                        + "to this word and logical one to the complement.")),
                    Paragraph(Text(
                        "The tensor matrix entry is the product of the local rotation entries, with the "
                        + "off-diagonal entry −i sin(θ/2) at each changed bit. Reading the tensor on the "
                        + "two basis words of the frame gives a_E I + a_{Eᶜ} X."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decoded-round-normal"),
                DeclarationHandle.Create(Module + "decoded_round_normal"),
                H("Majority bias and signed coherent coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/iverson2020logicalcoherence")),
                Blocks(
                    Paragraph(Text(
                        "At odd length the two mixed products are opposite pure imaginary numbers. "
                        + "The branch Gram matrix is the sum of the two squared amplitudes times the identity. "
                        + "These squares are independent sign weights with site means cos θ_j. "
                        + "Their difference summed over the representatives is the expected majority sign τ.")),
                    Paragraph(Text(
                        "The coefficient of i[X,ρ] is κ = −(b/2) ∏ sin θ_j, where "
                        + "b = choose(2r,r)/2^(2r). The signed sum comes from grouping the "
                        + "representatives by weight and applying the alternating partial binomial identity. "
                        + "For r = 1 the coefficient is −∏ sin θ_j/4, the sign in the three-site inverse.")),
                    Paragraph(Text(
                        "The decoded channel identity holds for every complex logical matrix."))),
                DescribeRole.Theorem))));
}
