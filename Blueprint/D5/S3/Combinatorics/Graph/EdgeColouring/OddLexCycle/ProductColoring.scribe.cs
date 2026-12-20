using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle;

internal sealed class OddLexCycleProductColoringDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/ProductColoring.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/banerjee2026oddlex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A distinguished matching and cyclic translations give an AVD total coloring for every positive-degree bipartite base.",
        H("Coloring odd-cycle lexicographic products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("producttotal"),
                DeclarationHandle.Create(Owner + "productTotal"),
                H("Constructing the proper total coloring"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use a four-color palette A and a separate n-color palette B_t for each base color t. Let B_1 correspond to the chosen matching. On the X side use vertex colors v_i. Within a matched X-fiber use edge colors e_i, and within an unmatched X-fiber use b_(1,i). On the Y side use vertex colors b_(1,2i) and edge colors e_i.")),
                    Paragraph(Text("For a base edge of color t the block entry at (i,j) uses b_(t,i+j). In a matching block replace entry (i,i) by the missing template color m_i. Each retained row and column is injective and omits precisely the replaced diagonal color b_(1,2i). A replaced color avoids the two internal edge colors and the X vertex color. The Y vertex color b_(1,2j) can collide with an external B_1 entry only at i = j, where the entry is replaced."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("producttotal-colors"),
                DeclarationHandle.Create(Owner + "productTotal_colors"),
                H("Color sets in the four fiber classes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write S for the colors at index i and on its incident edges. On a matched X-fiber, the A slice is all of A and the B_1 slice omits b_(1,2i). On an unmatched X-fiber, these slices are {v_i} and {b_(1,i−1), b_(1,i)}.")),
                    Paragraph(Text("On a matched Y-fiber, the A slice omits v_i and the B_1 slice is all of B_1. On an unmatched Y-fiber the slices are {e_(i−1), e_i} and {b_(1,2i)}. Each other B_t is present in full exactly when the base vertex has an incident edge of color t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("producttotal-avd"),
                DeclarationHandle.Create(Owner + "productTotal_avd"),
                H("Distinguishing adjacent vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Within a matched X-fiber or unmatched Y-fiber, use injectivity of doubling modulo odd n in the B_1 slice. Within an unmatched X-fiber or matched Y-fiber, use distinct consecutive v_i in the A slice. Across fibers the possible sizes of the A slice are 4 or 1 on X and 3 or 2 on Y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lex-odd-cycle-upper"),
                DeclarationHandle.Create(Owner + "lex_odd_cycle_upper"),
                H("The palette upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a finite bipartite base with d = Δ(G) > 0 and n = 2k+3, the sum palette has exactly nd+4 colors. The proof handles every bipartition and includes isolated vertices and incomplete matching coverage."))),
                DescribeRole.Theorem)),
        []));
}
