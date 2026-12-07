using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit.LandauFixed;

internal sealed class VerticalDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-base limits on the vertical edges of the Landau rectangle.",
        H("Fixed-base limits on the vertical edges of the Landau rectangle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("landau-right-normalized-limit"),
                DeclarationHandle.Create(Owner + "normalized_right_limit"),
                H("The fixed-base right edge retains its resonant coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real x>0 and c>1. Integrate x^s times the negative logarithmic "
                        + "derivative of zeta at s=c+it from height 1 to H and divide by H. "
                        + "The limit is the von Mangoldt value of x "
                        + "when x is a natural integer, and zero otherwise.")),
                    Paragraph(Text(
                        "Integrate the absolutely convergent series at real part c term "
                        + "by term. After normalization, each frequency log(x)-log(n) "
                        + "has a vanishing average unless it is zero. The summable "
                        + "coefficient norms dominate the averages for H>=1. For x=n>0 "
                        + "the factors x^c and n^c cancel, leaving the Mangoldt value."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("landau-left-normalized-limit"),
                DeclarationHandle.Create(Owner + "normalized_left_limit"),
                H("The fixed-base left edge has zero average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix x>1. Integrate x^s times the negative logarithmic derivative "
                        + "of zeta at s=-1/4+it from height 1 to H. Divide by H to "
                        + "obtain a normalized integral that tends to zero.")),
                    Paragraph(Text(
                        "The functional equation reflects the zeta term to real part 5/4. "
                        + "The normalized right-edge limit at reciprocal base 1/x is zero "
                        + "because 0<1/x<1. The logarithm has a sublinear integral by "
                        + "integration by parts. The tangent tends to a constant, which "
                        + "also averages to zero against the nonzero frequency log(x). "
                        + "The remaining terms decay and contribute zero after averaging."))),
                DescribeRole.Theorem))));
}
