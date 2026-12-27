using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class BiTagSixStateUniversalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal";

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed six-state word program returns the numerical partial value through its complete tape.",
        H("Numerical observation of the fixed six-state word machine"),
        Blocks(
            Result("word-value", "word_value_iff", "The word table returns exactly the numerical value",
                "The unchanged two-sided loader installs the fixed source table and query. "
                + "The terminal decoder reads the tag, ring and native result from the actual halted tape."),
            Result("word-halt-value", "word_halt_value", "Every physical halt has the right value",
                "A successful physical halt has a complete terminal payload. Its decoded value "
                + "belongs to the fixed partial evaluator's result."),
            Result("word-terminates", "word_terminates_iff", "Termination agrees without a decoder assumption",
                "The original computation is defined exactly when the six-state word table returns a halt."),
            Result("circuit-value", "circuit_value_iff", "The shared-exchange circuit gives the same value",
                "Replacing instruction selection leaves the original tape path, true halt and decoder unchanged."))));
}
