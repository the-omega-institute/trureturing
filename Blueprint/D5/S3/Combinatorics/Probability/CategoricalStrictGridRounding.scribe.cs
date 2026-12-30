using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalStrictGridRoundingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalStrictGridRounding", H("Strict integer lattice grids at every sufficiently large scale"), Blocks(
            Paragraph(Text("This is a general strict-real-to-integer rounding result for any finite integral surjective matrix and any integral coordinate caps. It requires no determinant bound. The estimate uses the actual unimodular split basis, preserves the prescribed target exactly and keeps every coordinate strictly inside its scaled box once the scale is sufficiently large.")),
            Describe.Lean(DescribeId.Create("strict-box-eventual-integer-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_integer_grid"),
                H("Every sufficiently large scale has an exact strictly feasible integer point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transform a strictly feasible real point by the inverse integral split basis. Keep its fixed image coordinates exactly scaled and round each free kernel coordinate down. The error in each original coordinate is at most the sum of the absolute coefficients of its split-basis row. A finite threshold from these row sums and the strict box margins guarantees strict integer feasibility at every larger scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-box-eventual-grid-arbitrary"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_grid_arbitrary"),
                H("Strict eventual grid for arbitrary finite coordinate indexing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual rank-nullity determines the free-coordinate size. Reindex the arbitrary finite columns to the split coordinate type, invoke exact strict grid rounding and transport the integer points back to their original coordinate labels."))), DescribeRole.Theorem)
        )));
}
