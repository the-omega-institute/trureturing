using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21;

internal sealed class ArithmeticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourteen integer boxes exclude all normalized order-21 profiles at span 35.",
        H("Certified integer exclusion at order 21"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder21-arithmetic-exclusion"),
                DeclarationHandle.Create(Prefix + "arithmetic_exclusion"), H("Exclusion of all six endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi")),
                Blocks(Paragraph(Text("Each box starts with the scalar intervals and all zero-inclusive widths, with one width restriction in the split cases. Each sweep preserves containment of an actual profile. Within each sweep the unit and triangular passes visit the cuts in the same direction. That direction alternates between sweeps. Each sweep then uses the four windows [3,13], [4,14], [7,17], [8,18]. The exact equalities between consecutive literal states are verified by kernel reduction on list vectors. At a terminal cut the upper bound is strictly below the lower bound. The fourteen cases cover H from 50 through 55 and the complete width domain at the selected cut."))), DescribeRole.Theorem))));
}
