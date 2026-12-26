using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class PackedWordXorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate addition coincides with XOR on the packed twelve-bit affine code.",
        H("Bitwise XOR on affine words"),
        Blocks(
            Paragraph(Text("Each axis uses the frozen four-digit addition table. The digit encoding uses two bits and the affine code places the scale in the higher six bits. The proof follows every bit through the two digit packs and the halfword pack.")),
            Describe.Lean(
                DescribeId.Create("affine-code-word-xor"),
                DeclarationHandle.Create($"{Module}.affineCode_wordXor"),
                H("XOR agrees with the packed code"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any two affine words, the natural number underlying the code of their coordinate sum is the bitwise XOR of the two codes."))),
                DescribeRole.Theorem))));
}
