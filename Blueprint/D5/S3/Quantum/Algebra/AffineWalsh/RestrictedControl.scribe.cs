using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class RestrictedControlDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl";

    private static DocumentBlock.Describe Refutation(string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With only composition, exchange, and constants 0 and 21, NAND and selection are impossible.",
        H("The three-word restriction on control"),
        Blocks(
            Paragraph(Text(
                "Starting from ordinary Boolean words, the operations preserve the three states zero, "
                + "the constant at the all-ones cell, and identity. Put zero below the other two states "
                + "and leave those two incomparable. Composition and exchange preserve this order, so "
                + "every fixed term in the restricted language preserves it.")),
            Refutation("nand_unrepresentable", "No NAND with restricted constants",
                "Fix the second input to 21. When the first input rises from 0 to 21, the required output falls from 21 to 0."),
            Refutation("select_unrepresentable", "No full selection with restricted constants",
                "Take the two branch words to be 21 and 0. As the control rises from 0 to 21 the required result falls from 21 to 0."))));
}
