using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralSineRatioEndpointDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralSineRatioEndpoint";
    private const string Digest = "An affine combination of sine ratios is bounded by its endpoint values.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Endpoint comparison for spectral sine ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-sine-ratio-endpoint"),
                DeclarationHandle.Create(Gid + ".spectral_sine_ratio_endpoint"),
                H("A sine-ratio combination is bounded by its two endpoint values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0<a<b<c<π and let k be real. For 0<x≤1, set "
                        + "Jb(x)=sin(bx)/sin(ax) and Jc(x)=sin(cx)/sin(ax). "
                        + "Then Jc(x)−k Jb(x) is at most the larger of "
                        + "c/a−k(b/a) and sin(c)/sin(a)−k sin(b)/sin(a). "
                        + "The first endpoint value is the limit at x=0.")),
                    Paragraph(Text(
                        "Use sinc to extend the two sine ratios continuously to zero. "
                        + "For a<b, the derivative of −Jb has numerator "
                        + "Wb(x)=a cos(ax) sin(bx)−b cos(bx) sin(ax) "
                        + "and denominator sin²(ax). Its Wronskian derivative is "
                        + "Wb′(x)=(b²−a²)sin(ax)sin(bx)>0 on (0,1). "
                        + "The analogous formula for Wc shows that Wc′/Wb′ is nonincreasing, "
                        + "using the monotonicity of sin(bx)/sin(cx).")),
                    Paragraph(Text(
                        "Cauchy's mean value theorem transfers derivative ratio order "
                        + "to the ratios on two adjacent intervals. First apply it to "
                        + "Wc and Wb, both of which vanish at zero, to order Wc/Wb. "
                        + "Apply it again to −Jc and −Jb, whose derivative ratio equals "
                        + "Wc/Wb. If Jc−k Jb exceeded both endpoint values at an interior "
                        + "sample, the earlier adjacent secant ratio would be below k "
                        + "and the later one above k, contradicting that order."))),
                DescribeRole.Theorem))));
}
