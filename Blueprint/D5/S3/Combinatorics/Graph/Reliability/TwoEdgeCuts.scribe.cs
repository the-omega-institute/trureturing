using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class TwoEdgeCutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/TwoEdgeCuts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The second question in Section 4 of Wu, Li, Luo and Lai, arXiv:2611.12302v1, asks how basis-cycle lengths and cutset structure can together improve estimates for the numbers of deletable edge sets and spanning trees. Compatible two-edge cuts give an explicit refinement.",
        H("Compatible two-edge cuts sharpen deletion and spanning-tree bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("connected-deletions-and-spanning-trees-le-cut-product"),
                DeclarationHandle.Create(Owner + "connected_deletions_and_spanning_trees_le_cut_product"),
                H("Cut-corrected coefficient bounds for connected deletions and labelled spanning trees"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let G be a finite connected multigraph with m edge labels and v vertices. Loops and distinct labels on parallel edges are allowed. Let r = m - v + 1. Take any binary basis of simple cycles and any partition of its index set into singletons and pairs of distinct indices.")),
                    Paragraph(Text("A singleton cycle of length c contributes 1 + cz. For a pair with lengths a and b and t shared labels, let k count the distinct unordered two-element sets whose labels can be assigned one to each cycle and whose deletion disconnects G. The factor is 1 + (a + b - t)z + (ab - t - binom(t, 2) - k)z². Let P be the product of these factors and P₀ be the product obtained by setting every k to zero.")),
                    Paragraph(Text("For every natural n, the number Fₙ of n-element label sets whose deletion keeps all vertices connected is at most the degree-n coefficient of P, which is at most the degree-n coefficient of P₀. Taking complements identifies the size-r connected deletions with the labelled spanning trees, so their common count is at most the degree-r coefficient of P. If any paired block has k > 0, the coefficient comparison between P and P₀ is strict both in degree two and in degree r.")),
                    Paragraph(Text("The matching of a connected deletion into distinct basis cycles assigns its labels to blocks. A pair receives at most two labels, and their deletion cannot disconnect the graph because they are a subset of the connected deletion. The block choices recover the original set by union. Their total size equals the size of that set, giving an injection into the choices counted by each product coefficient.")),
                    Paragraph(Text("In a pair, the t equal-label choices are removed from ab ordered choices, and each two-element subset of the overlap accounts for a duplicate order. Removing the k compatible cuts leaves the stated quadratic coefficient. Constant coefficients of one give strict improvement in degree two. At cycle rank the coefficient is the product of the factors' coefficients at their respective block sizes. A spanning tree supplies a connected deletion at that rank, so all the corresponding uncorrected coefficients are positive. Removing a positive number of choices in any pair makes the product strictly smaller."))),
                DescribeRole.Theorem)),
        []));
}
