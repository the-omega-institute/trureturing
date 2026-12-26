using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class NoExchangeControlDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl";

    private static DocumentBlock.Describe Theorem(string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exchange-free control terms share the packed XOR semantics and the A1 and A2 obstructions.",
        H("Control obstructions without halfword exchange"),
        Blocks(
            Theorem("eval_ontoAffineTerm", "Exchange-free evaluation agrees with packed XOR",
                "When no halfword exchange occurs, interpreting the term with the packed word XOR "
                + "returns the same affine pair as the coordinatewise interpreter at every assignment."),
            Theorem("nand_unrepresentable", "No NAND without exchange",
                "On the four assignments using ordinary words 0 and 21, the required NAND output "
                + "violates the affine four-corner equality in the lower half of the output word."),
            Theorem("select_unrepresentable", "No whole-word selection without exchange",
                "Fix the branch words to zero and identity. Both ordinary controls have zero multiplier, "
                + "so the preserved input multiplier agreement excludes the two different output multipliers."))));
}
