using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ShortMomentInvarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A short finite moment window cannot have a diagonal-invariant kernel at distinct nodes.",
        H("Diagonal escape from a short moment kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("short-moment-escape"),
                DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ShortMomentInvariance.short_moment_escape"),
                H("A short moment kernel contains a vector that leaves it under one shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a finite family of distinct nodes over a field label n amplitudes, and observe their first m scalar moments, with 0 < m < n. There exists a nonzero amplitude vector with vanishing observed moments for which multiplying each amplitude by its node gives a nonzero observation.")),
                    Paragraph(Text("The finite-dimensional rank bound first supplies a nonzero vector in the kernel. If every vector in the short kernel stayed there under node multiplication, iteration would give every higher scalar moment equal to zero. In particular the matching n-moment window would vanish. Its known Vandermonde injectivity contradicts the nonzero vector.")),
                    Paragraph(Text("The obstruction applies to finite wall rows consisting of successive phase moments. It concerns the finite observation map and its diagonal action."))),
                DescribeRole.Theorem)
        ), []));
}
