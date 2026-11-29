using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey;

internal sealed class FirstDifferenceColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first differing coordinate selects a factor edge color. Prefix fibres give an exact edge density and a bound for each color.",
        H("First-difference edge colorings of finite products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-difference-labeling"),
                DeclarationHandle.Create(Prefix + "labeling"),
                H("Product edge labeling"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Hamming/dibraccio2026decayramsey")),
                Blocks(Paragraph(Text("For two distinct product vertices, take the least coordinate where they differ and use that factor's edge color. The product color records both the coordinate and the factor color. This construction is used for the question after Proposition 1.5 of Decay-Ramsey Sequences."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-fibre-graph"),
                DeclarationHandle.Create(Prefix + "prefixGraph"),
                H("Graph of equal prefixes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two vertices are adjacent exactly when they are distinct and agree at every coordinate below j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("label-graph-prefix-containment"),
                DeclarationHandle.Create(Prefix + "labelGraph_le_prefixGraph"),
                H("Containment in prefix fibres"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any factor label k at coordinate j, every product edge with label (j, k) lies in a single prefix fibre below j."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triangle-free-product-label"),
                DeclarationHandle.Create(Prefix + "labelGraph_cliqueFree"),
                H("Triangle avoidance for a product label"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the factor label graph of k at coordinate j contains no triangle, the product label graph of (j, k) contains no triangle. The three edges of a product triangle with that label would project to a triangle in the factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-fibre-edge-count"),
                DeclarationHandle.Create(Prefix + "prefixGraph_card_edgeSet"),
                H("Exact prefix-graph edge count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite factors, let P count assignments to coordinates below j and T count assignments to the remaining coordinates. The prefix graph has exactly P times the binomial coefficient T choose two edges. The proof identifies its oriented edges with a prefix assignment and an oriented edge of the complete graph on the remaining assignments."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-fibre-edge-density"),
                DeclarationHandle.Create(Prefix + "prefixGraph_edge_density"),
                H("Exact prefix-graph edge density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite factors and product order N at least two, the prefix graph's edge count divided by N choose two equals (N − P) divided by P(N − 1), where P counts the prefix assignments."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("product-label-edge-bound"),
                DeclarationHandle.Create(Prefix + "prefix_mul_labelGraph_card_le"),
                H("Edge bound for a single product label"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite nonempty factors, multiply the number of edges with label (j, k) by the number P of prefix assignments below j. The result is at most N choose two, where N is the product order."))),
                DescribeRole.Theorem)),
        []));
}
