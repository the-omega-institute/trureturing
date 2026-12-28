using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class DigitTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DigitTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shared decimal logarithmic moment in the zero density", H("The shared decimal logarithmic moment in the zero density"),
        Blocks(
            Describe.Lean(DescribeId.Create("centered-digit-formula-density-limit"),
                DeclarationHandle.Create(Module + ".centered_digit_formulaDensity_limit"),
                H("Centered digit formula density limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The shared complete-decade moment cancels the density constant and gives the centered integral coefficient M_d/(2π). The mean of the bounded digit weight times the density remainder tends to zero."))),
                DescribeRole.Theorem))));
}
