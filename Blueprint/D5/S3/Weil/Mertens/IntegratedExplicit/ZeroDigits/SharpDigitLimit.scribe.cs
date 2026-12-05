using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class SharpDigitLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/SharpDigitLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp half-open centered digit limit", H("The sharp half-open centered digit limit"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-zero-centered-limit"),
                DeclarationHandle.Create(Module + ".strict_zero_centered_limit"),
                H("Strict zero centered limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Sum the logarithmic window errors over the digit cells and the enclosing prefix. Their sum divided by the decimal cutoff tends to zero."))),
                DescribeRole.Theorem))));
}
