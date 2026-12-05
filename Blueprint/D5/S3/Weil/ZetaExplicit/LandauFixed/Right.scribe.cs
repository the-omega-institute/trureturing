using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit.LandauFixed;

internal sealed class RightDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/LandauFixed/Right.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-base right edge of the Landau rectangle.",
        H("The fixed-base right edge of the Landau rectangle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("landau-right-normalized-limit"),
                DeclarationHandle.Create(Owner + "normalized_right_limit"),
                H("The fixed-base right edge retains its resonant coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real x>0 and c>1. Divide the right-edge integral between "
                        + "heights 1 and H by H. Its limit is the von Mangoldt value of x "
                        + "when x is a natural integer, and zero otherwise.")),
                    Paragraph(Text(
                        "Integrate the absolutely convergent series at real part c term "
                        + "by term. After normalization, each frequency log(x)-log(n) "
                        + "has a vanishing average unless it is zero. The summable "
                        + "coefficient norms dominate the averages for H>=1. For x=n>0 "
                        + "the factors x^c and n^c cancel, leaving the Mangoldt value."))),
                DescribeRole.Theorem))));
}
