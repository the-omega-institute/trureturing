using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit.LandauFixed;

internal sealed class LeftDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/LandauFixed/Left.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-base left edge of the Landau rectangle.",
        H("The fixed-base left edge of the Landau rectangle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("landau-left-normalized-limit"),
                DeclarationHandle.Create(Owner + "normalized_left_limit"),
                H("The fixed-base left edge has zero average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix x>1. The integral on the line at real part -1/4 from height 1 "
                        + "to H, divided by H, tends to zero as H tends to infinity.")),
                    Paragraph(Text(
                        "The functional equation reflects the zeta term to real part 5/4. "
                        + "The normalized right-edge limit at reciprocal base 1/x is zero "
                        + "because 0<1/x<1. The logarithm has a sublinear integral by "
                        + "integration by parts. The tangent tends to a constant, which "
                        + "also averages to zero against the nonzero frequency log(x). "
                        + "The remaining terms decay and contribute zero after averaging."))),
                DescribeRole.Theorem))));
}
