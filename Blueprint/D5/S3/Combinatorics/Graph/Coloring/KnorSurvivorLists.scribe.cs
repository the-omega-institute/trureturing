using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KnorSurvivorListsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/KnorSurvivorLists.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every bad six-list assignment yields a bad assignment on fourteen colors. Two sufficient conditions give colorings for specified list patterns.",
        H("Reducing the survivor list-coloring question"),
        Blocks(
            Describe.Lean(DescribeId.Create("small-pot"),
                DeclarationHandle.Create(Prefix + "smallPot"),
                H("The Small Pot Lemma"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a finite graph has a bad assignment of lists of size at least k, it has a bad assignment of k-element lists whose union has fewer elements than the vertex set. Choose a largest vertex subset for which the union of its lists is smaller than the subset. Hall gives distinct representatives for the complement after removing that union. The deficient subset therefore has a bad restriction which supplies the smaller palette. Noel, Reed, and Wu discuss earlier small-palette arguments by Kierstead and by Reed and Sudakov in Section 1 of A Proof of a Conjecture of Ohba. <https://arxiv.org/abs/1211.1999>"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-ten-fourteen-colors"),
                DeclarationHandle.Create(Prefix + "orderTen_exclusion_iff_fin14"),
                H("A finite palette for the exclusion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The order-ten exclusion holds exactly when every assignment of six-element subsets of a common fourteen-color palette to the fifteen edges of IsPH@CYDO admits a proper coloring of its conflict graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-pair-precoloring"),
                DeclarationHandle.Create(Prefix + "survivor_extends_precolor_two_pairs"),
                H("A certificate after precoloring two pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Edge numbers index the Lean endpoint table for the survivor. Use distinct rational colors on compatible pairs 2–5 and 4–7. After deleting the four precolored conflict-graph vertices and erasing both colors from every remaining list, edges 0, 1, 3, 9, and 10 must each retain at least five choices. Each of the other six edges must retain at least four. The coefficient with exponents one below these bounds is 1001 modulo 1009, so the precoloring extends."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-palettes"),
                DeclarationHandle.Create(Prefix + "survivor_color_of_cycle_palettes"),
                H("A sufficient palette configuration"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a common color on edges 2 and 5, three private colors on compatible pairs in the six-vertex core, and disjoint five-color palettes common to edges 4 and 10 and to edges 7 and 13 respectively. The common color and the private colors are disjoint from the two palettes, and the common color is distinct from the private colors. Each of edges 3, 11, and 12 needs at least three choices from the union of the two cycle palettes. Hall supplies distinct colors for these three edges, leaving at least two colors in each cycle palette for its two remaining edges."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-support-shapes"),
                DeclarationHandle.Create(Prefix + "survivor_color_of_support_shapes"),
                H("Support shapes force the cycle palettes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With six entries at each edge and at most fourteen colors, suppose a color common to edges 2 and 5 has support size at most twelve and all other supports have size at most six. The 90 incidences force thirteen size-six supports and one size-twelve support. If each other color occurs on one cycle side but is absent from the opposite reference edge, or has support exactly the core, the cycle palettes and private core colors meet the Hall coloring conditions."))),
                DescribeRole.Theorem))));
}
