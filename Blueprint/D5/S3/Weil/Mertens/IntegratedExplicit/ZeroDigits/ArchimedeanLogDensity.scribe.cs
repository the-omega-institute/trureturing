using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class ArchimedeanLogDensityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The logarithmic density from the Archimedean term", H("The logarithmic density from the Archimedean term"),
        Blocks(
            Describe.Lean(DescribeId.Create("exp-cos-log"),
                DeclarationHandle.Create(Module + ".exp_cos_log"),
                H("Exp cos log"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The half-line damped integral of (1 - cos(yu)) / u equals log(1 + y²) / 2. Differentiate under the integral and evaluate by the Laplace transform."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("regular-part-integrable"),
                DeclarationHandle.Create(Module + ".regularPart_integrable"),
                H("Regular part integrable"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Subtract the singular reference at the origin using the exponential divided difference. The remaining function is integrable on the positive ray."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("centered-term-exact"),
                DeclarationHandle.Create(Module + ".centeredTerm_exact"),
                H("Centered term exact"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The damped model extracts log(1 + y²) / 4 from the centered half-line integral."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("formula-density-log-limit"),
                DeclarationHandle.Create(Module + ".formulaDensity_log_limit"),
                H("Formula density log limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The cosine transform of the integrable regular part tends to zero. The normalized density equals log(y)/(2π) plus a constant and an error tending to zero."))),
                DescribeRole.Theorem))));
}
