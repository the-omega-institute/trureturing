using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class VioletJaegerIntervalsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A ribbon incidence has a violet and an emerald endpoint. Swapping the colors in the vertex sum puts the ribbon graph in the vertex order used by the concrete incidence graph. Distinct endpoint pairs let us recover each selected incidence from its unordered edge.",
        H("Incidence selections and hypertree intervals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spanning-tree-transport"),
                DeclarationHandle.Create(Prefix + "spanningTree_map_incidenceEdge_iff"),
                H("Transport of spanning trees"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Mapping the selected incidences to unordered edges preserves and reflects containment and the spanning-tree condition."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("incidence-subgraph"),
                DeclarationHandle.Create(Prefix + "existsUnique_incidenceSubgraph"),
                H("The incidence selection of a subgraph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every subgraph on the ambient vertices has a unique incidence selection. The same correspondence applies when the ambient graph consists of the incidences remaining after tour deletions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hypertree-coordinate"),
                DeclarationHandle.Create(Prefix + "hypertreeVector_map_incidenceEdge"),
                H("The emerald coordinate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The emerald coordinate counts the chosen incidences at that label and subtracts one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-order-partition"),
                DeclarationHandle.Create(Prefix + "hypertrees_fixed_order_partition"),
                H("The fixed-order interval partition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite connected incidence graph, every integer vector belongs to the activity interval of exactly one hypertree when all hypertrees use the same label order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-tour-prefix"),
                DeclarationHandle.Create(Prefix + "firstLabelOrder_ordered_prefix"),
                H("The shared ordered tour prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When two tours encounter every label and agree through a given time, the lists of labels sorted by first occurrence share a prefix containing the label at that time. The orders give each prefix label the same predecessors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("forced-incidence-disjointness"),
                DeclarationHandle.Create(Prefix + "ribbon_intervals_disjoint_of_forced_incidence"),
                H("Disjoint intervals at a forced incidence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a shared dart with opposite decisions, the tour intervals are disjoint if all spanning trees of the retaining degree in the common remaining graph use that incidence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-representative"),
                DeclarationHandle.Create(Prefix + "existsUnique_violetTree_of_mem_hypertrees"),
                H("The unique violet representative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree vector of any spanning tree of the full ribbon incidence graph has a violet Jaeger representative at the given base dart. At a first divergence, the tree that skips the incidence cannot have the same emerald degrees as the retaining tree because that incidence is forced for the retaining degree in the common remaining graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-partition"),
                DeclarationHandle.Create(Prefix + "violetIntervals_partition"),
                H("The violet tour interval partition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The violet Jaeger intervals of a finite connected ribbon incidence graph partition the integer lattice at any base dart. The first differing incidence gives both disjointness and the shared-prefix transfers that yield coverage among nearest hypertrees."))),
                DescribeRole.Theorem)),
        []));
}
