using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class BlockCriterionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A disjoint-block boundary criterion for selecting rows of a finite graph.",
        H("Disjoint blocks and row selection"),
        Blocks(
            Definition("closed-row", "Allowed row positions", "closedRow",
                "The closed neighborhood of a vertex consists of the vertex and its neighbors. "
                + "It is the set of positions permitted in that row of a matrix with the graph pattern."),
            Definition("closed-rows", "Closed neighborhood of a set", "closedRows",
                "The closed neighborhood of a vertex set is the union of the closed neighborhoods "
                + "of its members."),
            Definition("admissible-rows", "Admissible row set", "AdmissibleRows",
                "A row set is admissible at k if each nonempty subset J has at least k plus "
                + "the size of J vertices in its closed neighborhood."),
            Definition("block-inequalities", "Disjoint-block inequalities", "BlockInequalities",
                "For every family of t pairwise disjoint nonempty vertex sets with t at least two, "
                + "the sum of their boundary sizes is at least k(t−1). The boundary size of a "
                + "block is its closed neighborhood size minus its own size."),
            Describe.Lean(DescribeId.Create("block-inequalities-iff-admissible-rows"),
                DeclarationHandle.Create(Owner + "block_inequalities_iff_admissible_rows"),
                H("Equivalence under the global degree bound"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("blockInequalities"), F.Open, F.Id("G"), F.Comma, F.Id("k"), F.Close,
                    F.Sp, F.Iff, F.Sp, F.Exists, F.Sp, F.Id("I"), F.Comma, F.Sp,
                    F.Id("card"), F.Open, F.Id("I"), F.Close, F.Sp, F.Eq, F.Sp,
                    F.Id("n"), F.Minus, F.Id("k"), F.Sp, F.Land, F.Sp,
                    F.Id("admissibleRows"), F.Open, F.Id("G"), F.Comma, F.Id("k"), F.Comma,
                    F.Id("I"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let G be a finite simple graph on n vertices and let k be a "
                        + "natural number no greater than the degree of every vertex. The two "
                        + "conditions in the display are equivalent.")),
                    Paragraph(Text("Given an admissible row set, each block's boundary plus the "
                        + "number of its unselected vertices is at least k. For a block meeting "
                        + "the selection, apply the neighborhood surplus to the intersection. "
                        + "Otherwise apply the degree bound to one vertex of the block. Summing "
                        + "over the disjoint blocks charges at most k unselected vertices.")),
                    Paragraph(Text("Conversely, choose a largest admissible row set. A tight "
                        + "nonempty subset has neighborhood size equal to its size plus k. "
                        + "Neighborhood submodularity forces intersecting tight sets to have "
                        + "tight union, so maximal tight sets are pairwise disjoint. An "
                        + "unselected vertex cannot be added. Its singleton meets the degree "
                        + "bound, so a violated neighborhood inequality must expose a nonempty "
                        + "tight subset whose neighborhood already contains that vertex's "
                        + "closed neighborhood.")),
                    Paragraph(Text("Assign each unselected vertex to one such maximal tight "
                        + "set and enlarge each set by its assigned vertices. The blocks stay "
                        + "disjoint and their neighborhoods stay fixed. Each boundary becomes "
                        + "k minus the number assigned to that block. The block inequality "
                        + "therefore bounds the total unselected count by k. For zero or one "
                        + "block the same bound follows from the nonnegative boundaries."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
