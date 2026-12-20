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
                Blocks(Paragraph(Text("Edge numbers index the Lean endpoint table for the survivor. Prescribe one color on the compatible pair 2–5 and a different color on the compatible pair 4–7. Each prescribed color must belong to both lists of its pair. The color type has decidable equality so the two colors can be erased from each remaining finite list. After erasure, edges 0, 1, 3, 9, and 10 must each retain at least five choices. Each of the other six uncolored edges must retain at least four. The coefficient with exponents one below these bounds is 1001 modulo 1009. The modular list-coloring theorem colors the remaining vertices from the reduced lists, so the extension preserves both prescribed colors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-palettes"),
                DeclarationHandle.Create(Prefix + "survivor_color_of_cycle_palettes"),
                H("A sufficient palette configuration"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Edges 2 and 5 share a color, and every vertex of the six-vertex core admits a common palette of at least three colors for its three compatible pairs. Edges 4 and 10 share a palette of at least five colors, and so do edges 7 and 13. These two cycle palettes may overlap. They each avoid the core palette, and all three palettes exclude the color shared by edges 2 and 5. Each of edges 3, 11, and 12 admits at least three choices from the union of the cycle palettes. Hall supplies distinct colors for these three edges, leaving at least two choices in each cycle palette. Choose distinct colors for edges 4 and 10, choose a color for edge 13 different from the color on edge 10, and choose a color for edge 7 different from the color on edge 13. The only conflict between the two pairs is between edges 10 and 13."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-support-shapes"),
                DeclarationHandle.Create(Prefix + "survivor_color_of_support_shapes"),
                H("Support shapes force the cycle palettes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With six entries at each edge and at most fourteen colors, suppose a color common to edges 2 and 5 has support size at most twelve and all other supports have size at most six. The 90 incidences force thirteen size-six supports and one size-twelve support. If each other color occurs on one cycle side but is absent from the opposite reference edge, or has support exactly the core, the cycle palettes and private core colors meet the Hall coloring conditions."))),
                DescribeRole.Theorem))));
}
