using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class VioletJaegerTourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each incidence has a dart at each endpoint. A ribbon rotation is cyclic on each vertex star. At a retained incidence the tour crosses to the opposite dart before rotating. At an omitted incidence it rotates at the current vertex.",
        H("Ribbon tours and the first differing decision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("forest-cycles"),
                DeclarationHandle.Create(Prefix + "sameCycle_iff_reachable"),
                H("Forest tour cycles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite incidence set with distinct endpoint pairs, the tour darts are in the same permutation cycle exactly when their tails are connected in the retained forest. Adding a forest edge exchanges the successors of its opposite darts and joins their two cycles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tree-cycle"),
                DeclarationHandle.Create(Prefix + "tour_isCycleOn_univ_of_isTree"),
                H("The spanning-tree tour"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the retained graph is a spanning tree, all darts of the ambient incidence graph belong to one tour cycle."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-divergence"),
                DeclarationHandle.Create(Prefix + "violet_first_divergence"),
                H("The first different successor is at a violet dart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two distinct retained sets with violet Jaeger tours from the same base agree through the first dart where one keeps the incidence and the other skips it, provided the first tour visits every dart. This dart is violet because an earlier reading at the opposite end would already have distinguished the tours."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("label-prefix"),
                DeclarationHandle.Create(Prefix + "firstLabelOrder_prefix"),
                H("The common first-label prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The label at either dart of an incidence is its emerald endpoint. When both tours encounter every label, agreement through a given dart gives the same first-occurrence times up to that dart. The label at the dart itself belongs to the common initial segment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-deletions"),
                DeclarationHandle.Create(Prefix + "remaining_eq"),
                H("The common remaining incidence graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Agreement on the darts and decisions strictly before a given time makes the same deletions in both runs. Every retained incidence survives the deletions of its own run."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-sides"),
                DeclarationHandle.Create(Prefix + "first_divergence_cut_sides"),
                H("The first differing decision crosses the erased tree cut"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Erase the first differing incidence from the retaining forest. Every dart up to and including the divergent violet dart lies in the component of its violet endpoint. The two endpoints are disconnected after erasure, and the next dart is read at the emerald endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-segment"),
                DeclarationHandle.Create(Prefix + "visit_cut_segment"),
                H("The tour segment in the entered component"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After crossing a retained incidence of a finite ribbon forest with distinct endpoint pairs, the tour reaches every dart on the entered side of the erased incidence along a segment wholly within that side. The conclusion applies to a crossing from either color."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("crossing-cut-deletions"),
                DeclarationHandle.Create(Prefix + "crossing_deleted_before_violet_visit"),
                H("Earlier deletion of the other crossings into the emerald side"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a retained violet dart, every other incidence with its emerald endpoint inside the entered component and its violet endpoint outside was omitted and already read in a violet Jaeger tour. Hence it is absent from the remaining incidence set, including at a first divergence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-representative-exists"),
                DeclarationHandle.Create(Prefix + "exists_violetJaeger_of_isTree"),
                H("A violet Jaeger representative for each emerald degree vector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/RibbonEmbeddings/kalmantothmeresz2020hypergraph")),
                Blocks(Paragraph(Text("For any base dart in a finite ribbon incidence graph with distinct endpoint pairs, every spanning tree's full emerald degree vector is realized by a violet Jaeger spanning tree. Minimize the lexicographic tour decisions on the finite family of spanning trees with those degrees, preferring omission at violet darts and retention at emerald darts. If an omitted incidence is first read at emerald, exchanging it with the first tree edge of the path from that emerald vertex preserves the degrees. The cut-segment property shows that the first changed decision improves the word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("emerald-degree-sum"),
                DeclarationHandle.Create(Prefix + "sum_emeraldDegree"),
                H("Emerald degrees count the retained incidences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The retained incidences partition into fibers of the emerald endpoint map. Summing the fiber cardinalities over all emerald labels counts each retained incidence once."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tree-emerald-degree-sum"),
                DeclarationHandle.Create(Prefix + "sum_emeraldDegree_of_isTree"),
                H("The emerald degree sum of a spanning tree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With distinct endpoint pairs, the retained incidences correspond bijectively to edges of the retained simple graph. In a spanning tree, the sum of the emerald degrees is therefore the total number of vertices of both colors minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hypertree-coordinate-sum"),
                DeclarationHandle.Create(Prefix + "sum_emeraldDegree_sub_one_of_isTree"),
                H("The constant total of the integer hypertree coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtracting one from each emerald degree in the integers removes the number of emerald labels from the degree sum. Every spanning tree thus gives the same coordinate total, the number of violet vertices minus one."))),
                DescribeRole.Theorem)),
        []));
}
