using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherIlluminationBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An estimate for the skew maximum from composition lengths and tails of large parts.",
        H("Bounds for northwest-lit nodes"),
        Blocks(
            Describe.Lean(DescribeId.Create("total-nodes-normalized-bounds"),
                DeclarationHandle.Create(Owner + "totalNodes_normalized_bounds"),
                H("The mean node count differs from the mean length by at most two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For n > 0, subtract (n + 1) / 2 from the average node count, which is the total "
                        + "divided by 2 raised to n − 1. The difference lies in the closed interval from "
                        + "zero to two. Complementation of the subsets of the n − 1 interior cuts gives the "
                        + "mean length. Count the excess of the maximum skew height over the length by its "
                        + "integer tails, bounding each tail by summing over possible positions of a tall "
                        + "part from the right."))),
                DescribeRole.Theorem))));
}
