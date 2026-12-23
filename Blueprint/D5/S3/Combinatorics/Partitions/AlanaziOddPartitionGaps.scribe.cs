using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class AlanaziOddPartitionGapsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/alanazi2026inequalities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-block partition fibers correspond to weighted gaps.",
        H("Staircase removal for partitions separated by parity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("separated-parity-family"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Partitions/AlanaziOddPartitionGaps.InSeparatedFamily"),
                H("Separation by parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A partition has no parts equal to one. Its designated lower-parity parts "
                    + "are distinct and strictly smaller than all parts of the other parity."))),
                DescribeRole.Definition),
            Paragraph(Text(
                "With fixed block sizes, halving the parts and subtracting the lower staircase "
                + "gives a weakly increasing positive tuple. Its first entry minus one and its "
                + "successive differences form nonnegative gaps, with weights from the total "
                + "length down to one. At odd total weight the number of odd parts is odd.")))));
}
