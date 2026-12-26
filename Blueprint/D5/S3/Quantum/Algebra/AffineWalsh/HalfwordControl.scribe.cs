using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class HalfwordControlDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Halfword exchange produces controls for whole-word selection and closed NAND.",
        H("Halfword control for whole-word selection and NAND"),
        Blocks(
            Paragraph(Text("The extra halfword exchange interchanges scale and shift and applying it twice restores the input. The ordinary Boolean codes are 0 and 21. Exchange yields the zero operation and the identity operation, with codes 0 and 1344. The composition convention applies the right operand first.")),
            Describe.Lean(
                DescribeId.Create("select-logic-word"),
                DeclarationHandle.Create($"{Module}.select_logicWord"),
                H("Selection and evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The control word 0 (false) selects the entire first word. The control word 21 (true) selects the entire second word. This holds for any pair of affine words. Evaluating the selected word at any cell gives the value of that branch at the same cell."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-logic-word"),
                DeclarationHandle.Create($"{Module}.nand_logicWord"),
                H("Closed ordinary-code NAND"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any two Boolean inputs, the fixed expression returns the ordinary code of their NAND. The outputs for the ordered input-code pairs (0, 0), (0, 21), (21, 0) and (21, 21) are respectively 21, 21, 21 and 0."))),
                DescribeRole.Theorem))));
}
