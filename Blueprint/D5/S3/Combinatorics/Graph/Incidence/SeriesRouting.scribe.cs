using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;
internal sealed class SeriesRoutingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conserved flows identify a lossless record-routing quotient for equal characters with the same eligibility.",
        H("Series compression of absolute character routing"), Blocks(
            Describe.Lean(DescribeId.Create("eligible-class-routing"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.eligible_quotient_dominates"),
                H("Consolidate on one eligible record per character class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Rows are convex in the distributed class mass. A record with actual positive allocation dominates the current split. Quotient and lift keep all item masses exact; the result has no cross-record quotas."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subdivision-routing-ceilings"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.subdivide_same_ceilings"),
                H("Subdivide without changing the optimized score"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Every new degree-two conservation equation identifies the adjacent edge flows. The original endpoint equations then match exactly, including an original loop. The two router families have the same upper bounds under common eligibility and positive total edge weight; this is an absolute-row statement, not a CFC operator result."))), DescribeRole.Theorem),
            Paragraph(Text("Equal eligibility matters: two unit copies of the same sign eligible at {0,1} and {1,2}, with an independent sign of mass two forced to record 1, score four at the separate records 0 and 2 but only two when merged onto the common record.")))));
}
