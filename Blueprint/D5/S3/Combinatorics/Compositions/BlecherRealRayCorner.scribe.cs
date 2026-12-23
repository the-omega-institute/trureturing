using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherRealRayCornerDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real northwest rays and their lattice-corner test in composition bargraphs.",
        H("Real northwest-ray visibility"),
        Blocks(
            Describe.Lean(DescribeId.Create("nw-ray-visible"),
                DeclarationHandle.Create(Owner + "NwRayVisible"),
                H("A clear northwest ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The ray toward the light from (x,y) visits (x − t,y + t) "
                    + "for all real t > 0. Each occupied open unit square obstructs it. Boundary "
                    + "contact permits grazing when the ray misses every occupied open square."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("nw-ray-column-clearance"),
                DeclarationHandle.Create(Owner + "nwRayVisible_iff_column_clearance"),
                H("Column clearance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For y ≥ 0, each column i with i < x must have its top at or "
                    + "below the height of the ray at the right boundary, or at or below y. "
                    + "If both fail, the floor of the entry height identifies an occupied row. "
                    + "Moving a positive distance smaller than the room in that row and column "
                    + "supplies a point strictly inside the obstructing square."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nw-ray-corner-lit"),
                DeclarationHandle.Create(Owner + "nwRayVisible_iff_cornerLit"),
                H("The lattice-corner criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At an integral x within the bargraph span, each reached "
                    + "column lies wholly to the west. For each i < x the conserved intercept "
                    + "x + y must be at least i + 1 + height(i). Equality permits grazing. "
                    + "The maximum of the predecessor heights in skew coordinates gives CornerLit. "
                    + "The correspondence includes both ends of the span."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nw-ray-predecessor-cutoff"),
                DeclarationHandle.Create(Owner + "cornerLit_iff_predecessor_cutoff"),
                H("The predecessor inequalities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The arithmetic corner test requires the cutoff for every "
                    + "preceding column. At x = 0 the predecessor list is empty."))),
                DescribeRole.Theorem))));
}
