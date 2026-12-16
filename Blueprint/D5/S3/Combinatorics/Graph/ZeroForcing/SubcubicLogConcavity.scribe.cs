using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicLogConcavityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/kishore2026zeroforcing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary white counts fail log-concavity at order 35. A component test gives a sufficient condition at rank three.",
        H("Ordinary zero forcing for subcubic complements"),
        Blocks(
            Entry("whiteCoefficient", "Coefficients by white-set size", DescribeRole.Definition,
                "The coefficient at rank j counts sets of j initially white vertices whose complementary blue set forces the graph. A zero-forcing derivation uses the original inductive color-change rule."),
            Entry("failure_rank", "Only white ranks two and three can fail", DescribeRole.Theorem,
                "For a subcubic complement, a strict log-concavity failure at rank i plus one requires i equal to one or two. At rank one, successful pairs use only vertices whose singleton succeeds, so the number of pairs is bounded by the square of the singleton count. At ranks at least four, the next coefficient vanishes because a first force would require at least four complement neighbors."),
            Entry("rank_two", "The rank-two inequality for ordinary zero forcing", DescribeRole.Theorem,
                "On every finite simple graph, the square of the successful pair count is at least the product of the singleton and triple counts. A successful triple has no twin pair. For each successful singleton and triple, at least two vertices of the triple can be paired with the singleton. Each resulting choice determines two successful pairs and marks one endpoint of the first pair. The original triple and choice can be recovered from this data."),
            Entry("failure_rank_three", "Only white rank three can fail in a subcubic complement", DescribeRole.Theorem,
                "Combining the rank-two inequality with the existing exclusions leaves white rank three as the only possible strict failure for a subcubic complement."),
            Entry("failure_order_ge_five", "A strict failure needs at least five vertices", DescribeRole.Theorem,
                "A strict failure requires a successful four-set. Its first force uses a source outside that four-set."),
            Entry("componentCount", "Coefficient contribution of one complement component", DescribeRole.Definition,
                "At white rank k, count successful sets containing at least k minus one vertices in the specified component of the complement."),
            Entry("component_bound", "A componentwise bound at white rank three", DescribeRole.Theorem,
                "Let H be a finite simple graph with decidable adjacency, let n be its order, and count ordinary forcing in its complement. If the square of the rank-three contribution of each component of H is at least n choose 2 times its rank-four contribution, then the square of the total rank-three count is at least the product of the rank-two and rank-four counts. A first force leaves all its other white vertices adjacent to its source in H. At ranks three and four, this determines a unique component containing all but at most one white vertex. Summing over components and using the pair count bound gives the inequality."),
            Entry("order35_exists", "A strict failure at order 35", DescribeRole.Theorem,
                "There exists a simple graph H on Fin 35 with decidable adjacency and every H-degree at most three. In the complement of H, the ordinary white counts at ranks zero through four are 1, 35, 585, 190, and 62. Every rank at least five has count zero. The square of 190 is strictly less than 585 times 62. The concrete checker input witness consists of the four-cycle 01230 with pendant edges 04 and 15, nine disjoint paths on three vertices, and a single edge. The reusable enumeration reverses the first force from each successful white set, following Kishore's first-force observation in §2. The proof verifies the degree bound and computes the five counts using the soundness equality coefficient_eq_families. SubcubicComponentCounts.order35_minimum_of_component_bound uses this strict failure for the existence half of the minimum asked for after Kishore's Proposition 5."))));

    private static DocumentBlock Entry(string name, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("subcubic-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);
}
