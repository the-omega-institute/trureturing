using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class SyndromeContrastDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.";

    private static AssessedProvenance CoherentNoise() => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent parity measurements after coherent repetition rotations distinguish logical inputs only at even length.",
        H("Logical information in the repetition syndrome"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-syndrome-born-law"),
                DeclarationHandle.Create(Module + "born_law_odd"),
                H("Odd-length syndrome law"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "A joint parity projector selects two complementary basis words. Restrict the rotated encoding "
                    + "to those two rows and expand the trace against the input. The two squared amplitudes give the "
                    + "product-Bernoulli pushforward. At odd length the complementary product is purely imaginary, "
                    + "so its real part vanishes and the mass is independent of the logical input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("even-syndrome-born-law"),
                DeclarationHandle.Create(Module + "born_law_even"),
                H("Even-length syndrome law"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "At even length the complementary product has real phase (−1)^(n/2) times the parity "
                    + "of the flip subset. Multiplying the measured signs over disjoint adjacent pairs gives "
                    + "that subset parity. The resulting signed interference is proportional to the logical "
                    + "Pauli X expectation and the product of the sines of the rotation angles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("even-syndrome-total-variation"),
                DeclarationHandle.Create(Module + "born_law_even_tv"),
                H("Total variation of the even-length syndrome"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "Subtract the laws at the same angles. All outcomes have the same absolute difference. "
                    + "Summing over the 2^(n−1) choices of adjacent check bits cancels the power of two "
                    + "in the pointwise coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-parity-preserves-total-variation"),
                DeclarationHandle.Create(Module + "chi_preserves_tv"),
                H("A single measured sign preserves total variation"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "At even length each sign class has a common signed mass difference, so summing within "
                    + "each class before taking absolute values keeps the full distance. At odd length both "
                    + "input laws agree at each outcome."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("x-eigenstates-syndrome-distance"),
                DeclarationHandle.Create(Module + "x_eigenstates_even_tv"),
                H("Distance between opposite logical X eigenstates"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "The two normalized eigenprojectors have Pauli X expectations +1 and −1. Substitution "
                    + "gives the absolute product of the sines of the rotation angles."))),
                DescribeRole.Theorem))));
}
