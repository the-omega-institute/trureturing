using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class NormalizedPositiveFrequencyKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/NormalizedPositiveFrequencyKernel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized positive frequency kernel", H("A normalized positive frequency kernel"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-normalized-autocorrelation"),
                DeclarationHandle.Create(Module + ".exists_normalized_autocorrelation"),
                H("Exists normalized autocorrelation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Normalize a real even smooth bump autocorrelation at zero. It is supported strictly below the first prime frequency. In the angular-frequency convention the cosine transform is a nonnegative Schwartz function of mass 2π, so dividing by 2π gives unit integral and the required moment."))),
                DescribeRole.Theorem))));
}
