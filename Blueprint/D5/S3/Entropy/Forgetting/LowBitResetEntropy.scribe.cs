using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Entropy.Forgetting;

internal sealed class LowBitResetEntropyDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Entropy/Forgetting/LowBitResetEntropy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A deterministic reset joins each pair of words that differ in the low bit.",
        H("Shannon entropy of a low-bit reset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("low-bit-reset"),
                DeclarationHandle.Create(Gid + ".lowBitReset"),
                H("Clear the low bit of a finite word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write the input as twice its quotient by two plus its low bit. "
                    + "The reset keeps that quotient and sets the low bit to zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reset-carrier-and-fibers"),
                DeclarationHandle.Create(Gid + ".reset_carrier_and_fibers"),
                H("Each reachable word has two preimages"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each pair contributes its even word to the image. Distinct pairs "
                    + "give distinct outputs, and the two values of the low bit give "
                    + "the two preimages of each such output."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-reset-shannon-bit"),
                DeclarationHandle.Create(Gid + ".uniform_reset_shannon_bit"),
                H("A uniform input loses one Shannon bit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On a nonempty word carrier the reset adds the two equal masses "
                    + "in every pair. The output is uniform on the even words, with "
                    + "zero mass on odd words. The two uniform entropies differ by "
                    + "the natural logarithm of two, which is one Shannon bit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reset-preserves-entropy-iff"),
                DeclarationHandle.Create(Gid + ".reset_preserves_entropy_iff"),
                H("Exact prior condition for preservation of entropy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a probability law, deterministic forgetting preserves Shannon "
                    + "entropy exactly when the input support stays injective. Here the "
                    + "only possible collision is between the two words of one pair. "
                    + "Thus at most one of these two words can have positive mass. "
                    + "A law already supported on even words satisfies this condition."))),
                DescribeRole.Theorem))));
}
