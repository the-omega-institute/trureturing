using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class CenteredCosineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/CenteredCosine";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered cosine test of the integrated explicit formula", H("Centered cosine test of the integrated explicit formula"),
        Blocks(
            Describe.Lean(DescribeId.Create("centered-smoothed-occurrence-density"),
                DeclarationHandle.Create(Module + ".centered_smoothed_occurrence_density"),
                H("Centered smoothed occurrence density"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Apply the closed-gap restricted test to kappa(u) times (cos(yu) - 1). The product vanishes at zero. The cosine addition identity and conjugation symmetry give the shift of the full signed occurrence sum, with a factor of two on the positive-log-axis integral."))),
                DescribeRole.Theorem))));
}
