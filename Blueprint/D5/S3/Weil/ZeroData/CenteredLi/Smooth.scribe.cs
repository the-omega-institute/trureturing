using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class SmoothDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Smooth.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The logarithmic smooth count contributes a vanishing square mean at square-root height.",
        H("A vanishing moving smooth head"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("maindensity-square-intervalintegrable"),
                DeclarationHandle.Create(Prefix + "mainDensity_square_intervalIntegrable"),
                H("MainDensity square intervalIntegrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every U>0, the square of the logarithmic main density is interval integrable from zero to U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-maindensity-square"),
                DeclarationHandle.Create(Prefix + "integral_mainDensity_square"),
                H("Integral mainDensity square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every U>0, the integral from zero to U of mainDensity(t) squared is U/(4 pi squared) times ((log(U/(2 pi))-1) squared+1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smoothamplitude"),
                DeclarationHandle.Create(Prefix + "smoothAmplitude"),
                H("SmoothAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real t the smooth complex amplitude is a(t) times the real main density at t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-smoothamplitude"),
                DeclarationHandle.Create(Prefix + "measurable_smoothAmplitude"),
                H("Measurable smoothAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The smooth complex amplitude is measurable on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smoothamplitude-weighted-sq"),
                DeclarationHandle.Create(Prefix + "smoothAmplitude_weighted_sq"),
                H("SmoothAmplitude weighted sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, D(t) times the squared norm of the smooth amplitude equals mainDensity(t) squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smoothhead-meansquare-bound"),
                DeclarationHandle.Create(Prefix + "smoothHead_meanSquare_bound"),
                H("SmoothHead meanSquare bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every U>0 and natural N, the square mean of J(U) is at most 2U/(pi N) times ((log(U/(2 pi))-1) squared+1). The statement includes N=0 under real division by zero and the empty-sum convention."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tendsto-smoothhead-meannorm-sqrt"),
                DeclarationHandle.Create(Prefix + "tendsto_smoothHead_meanNorm_sqrt"),
                H("Tendsto smoothHead meanNorm sqrt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The root mean square of J(sqrt(N)) tends to zero as the natural sample size N tends to infinity."))),
                DescribeRole.Theorem))));
}
