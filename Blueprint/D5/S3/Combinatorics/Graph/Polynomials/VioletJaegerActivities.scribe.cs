using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class VioletJaegerActivitiesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spanning trees give a graphic matroid on the actual edges of a finite connected graph. A forced incidence in a remaining incidence graph yields reciprocal transfers of emerald degrees.",
        H("Graphic exchange for violet Jaeger trees"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("violet-jaeger-spanning-tree-exchange"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.spanningTree_exchange"),
                H("Exchange of spanning tree edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Removing a tree edge disconnects its endpoints in the resulting forest. A walk in the other spanning tree crosses between forest components. Adding that crossing edge preserves acyclicity and restores the original edge count. Extending the forest to a spanning tree then gives equality by the edge count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-jaeger-graphic-bases"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.graphicMatroid_isBase"),
                H("Graphic bases are spanning trees"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A set of unordered vertex pairs is a basis exactly when it is an ambient edge subset and its graph on the full vertex type is a tree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-jaeger-emerald-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.groupedCount_eq_emeraldDegree"),
                H("Partition counts are emerald degrees"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each actual incidence has a unique emerald endpoint. The edges with a given emerald label are precisely the incidence set of that vertex in the selected graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-jaeger-forced-incidence-exchange"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.reciprocal_transfer_of_forced_incidence"),
                H("Reciprocal exchange at a forced incidence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose one spanning tree skips an incidence and every spanning tree with the retaining tree’s emerald degrees uses that incidence. Splitting off the incidence as a singleton gives reciprocal degree transfers with a distinct emerald vertex. The resulting spanning trees reverse the incidence decisions.")),
                    Paragraph(Text("Applying this exchange at the first differing tour step requires proving that the two tours determine the same remaining incidence graph, that both representatives survive in it, and that the retaining Bernardi decision forces the incidence within its degree class. [Bernardi process and violet Jaeger trees](https://alco.centre-mersenne.org/item/10.5802/alco.129.pdf)"))),
                DescribeRole.Theorem)),
        []));
}
