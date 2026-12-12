using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class ConditionedCapExternalFieldsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict two-site conditional attraction in the diamond cap sector",
        H("Strict two-site conditional attraction in the diamond cap sector"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-refined-cap-table"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.refined_table_counts"),
                H("Two free cap labels give an exact two-by-two table"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After pinning all other residual cap labels to be absent, the zero-cap cell retains the entire through-only count. A one-cap cell permits a compensating through tile at any other site."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-refined-cap-field-response"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.field_tilt_strict_response"),
                H("The response stays strictly positive at all positive rational activities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This determinant test gives a direct conditional negative association obstruction already at m = 3 and 4. The literal sampler-to-transfer bridge is separate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-refined-cap-attraction-threshold-graph"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.count_positive_pair_threshold"),
                H("The determinant-positive pairs form a threshold graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Allow arbitrary nonnegative rational activities on all sites. The complementary shifted field controls the sign, so every induced graph of attracting pairs has an isolated or universal vertex. The graph concerns the exact count polynomial and does not assume a physical sampler realization."))), DescribeRole.Theorem))));
}
