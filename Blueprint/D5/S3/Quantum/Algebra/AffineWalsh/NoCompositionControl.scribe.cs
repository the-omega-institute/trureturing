using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class NoCompositionControlDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl";

    private static DocumentBlock.Describe Theorem(string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "XOR and halfword exchange preserve the four-corner sum and cannot realize NAND or selection.",
        H("Four-corner obstruction without composition"),
        Blocks(
            Theorem("eval_rectangle", "Preservation of an XOR parallelogram",
                "For every fixed term using XOR and exchange, if four assignments give equal XOR sums "
                + "along both diagonals at every variable, their output words do so as well."),
            Theorem("nand_unrepresentable", "No NAND without composition",
                "The four Boolean assignments satisfy the input condition, but NAND has three outputs "
                + "coded 21 and one output coded 0, yielding different diagonal sums."),
            Theorem("select_unrepresentable", "No whole-word selection without composition",
                "Feed the first branch the code 21 and the second branch the XOR of 21 and the "
                + "second Boolean input. The resulting four outputs have the NAND obstruction."))));
}
