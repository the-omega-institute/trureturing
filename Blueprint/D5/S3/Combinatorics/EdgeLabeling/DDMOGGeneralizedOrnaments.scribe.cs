using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGGeneralizedOrnamentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Internal arc counts of generalized DDMOG ornaments.",
        H("Generalized DDMOG ornaments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-generalized-small-ornament-exclusion"),
                DeclarationHandle.Create(Prefix + "counts_eq_empty_of_le_three"),
                H("At least four high labels are required"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("This is the internal-arc question of Question 1.11 in the "
                        + "generalized attachment model of Definition 4.1 and equation (7), "
                        + "in Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1. "
                        + "The weighted sum of Definitions 1.4 and 1.5 has its own attachment rule.")),
                    Paragraph(Text("The base has a specified consecutive DDM labeling. The "
                        + "oriented join retains each internal arc relation and may add cross arcs "
                        + "in either direction. Its consecutive labeling leaves the ornament the "
                        + "upper block of labels. The parameter s counts base vertices incident "
                        + "to a cross arc, and the arc count is taken in the ornament digraph.")),
                    Paragraph(Text("At an attachment site the two cross-neighbor sums agree, "
                        + "since both the base and joined weights are zero. A nonzero row on "
                        + "at most three positive distinct labels would require one label to "
                        + "be the sum of two others. For a positive base order n and at most "
                        + "three consecutive high labels, the largest label is at most n + 3. "
                        + "The two smallest sum to 2n + 3, which is strictly larger."))),
                DescribeRole.Theorem)))));
}
