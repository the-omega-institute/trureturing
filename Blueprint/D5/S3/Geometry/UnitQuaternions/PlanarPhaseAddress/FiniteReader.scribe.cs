using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class FiniteReaderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact four-digit planar phase table.",
        H("The four-digit phase table"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("planar-phase-unit-values"),
                DeclarationHandle.Create(Module + "coordinates_distinct_and_unit"),
                H("The ten unit phases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ten distinct unit phases are 1, -1, i, -i, (3+4i)/5, (3-4i)/5, (-3+4i)/5, (-3-4i)/5, (-4+3i)/5, and (-4-3i)/5."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-table-masses"),
                DeclarationHandle.Create(Module + "table_mass"),
                H("Exact masses of the ten phase labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For address digits a, b, c, d, the zero-based table row is 4a+b and the column is 4c+d. The entry is one of the ten labels. The checker sums the projective determinant area of each cell into one rational mass per label. Their numerators are 358, 288, 204, 204, 300, 300, 225, 225, 100, and 100 over the common denominator 2304."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-depth-three-common-denominator"),
                DeclarationHandle.Create(Module + "depth_three_common_denominator"),
                H("The least common denominator at depth three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The least common denominator of the 64 depth-three cell areas is 141120. The cells 330, 030, 001 and 010 already force it by their reduced denominators 64, 98, 72 and 105."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-three-digit-obstruction"),
                DeclarationHandle.Create(Module + "fewer_digits_impossible"),
                H("The denominator obstruction at smaller depths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every depth up to three, multiplying each cell area by 141120 yields an integer. The target mass 25/256 becomes 55125/4 under the same scaling, so no labeling at those depths realizes the law."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-central-mass"),
                DeclarationHandle.Create(Module + "central_descendant_mass"),
                H("Four equal areas below the central prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the four immediate children of the three-central-digit prefix has mass 1/256. The prefix is 333 in this numbering and 000 in the source numbering with center digit zero. Three central operations give equal heights, and the next child has one quarter of the parent area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-off-center-dyadic-bound"),
                DeclarationHandle.Create(Module + "off_center_dyadic_bound"),
                H("The denominator away from the central prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the other 252 depth-four cells has at most seven factors of two in its reduced area denominator."))),
                DescribeRole.Theorem),
            Paragraph(Text("The authoritative table and the conversion of the two numbering conventions are recorded in trureturing-books issue 6142, comment 7435802996, cited by formalization request 1594.")))));
}
