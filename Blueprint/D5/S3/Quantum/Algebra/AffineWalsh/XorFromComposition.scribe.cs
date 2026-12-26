using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class XorFromCompositionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition and halfword exchange simulate all packed XORs with one translation constant.",
        H("Defining XOR with composition and halfword exchange"),
        Blocks(
            Paragraph(Text(
                "The constants used by the replacement are 0 and the all-ones translation with code 1365. "
                + "Applying a word to zero reads its lower half as an ordinary word. First exchanging the "
                + "halves gives the upper half by the same readout. The fixed translation and exchange "
                + "lift each ordinary word to an operation with identity multiplier.")),
            Describe.Lean(
                DescribeId.Create("xor-term-eval"),
                DeclarationHandle.Create($"{Module}.xorTerm_eval"),
                H("Uniform replacement for packed XOR"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every assignment, the replacement term evaluates to the coordinate sum of "
                    + "the two operand values. The packed-word bridge identifies that sum with bitwise XOR."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eliminating-xor"),
                DeclarationHandle.Create($"{Module}.eliminating_xor"),
                H("XOR elimination for fixed terms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every fixed term has a translation with the same value at every assignment. "
                    + "The translation removes all XOR nodes and keeps every original leaf."))),
                DescribeRole.Theorem))));
}
