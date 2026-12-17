using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicSizeReductionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The graph bounds reduce any violating complement component below order thirty-five to the finite catalog range.",
        H("Order of a violating complement component"),
        Blocks(
            Entry("productive_deletion_bound", "Deletion bound for productive triples",
                "In a subcubic complement of ambient order at least five, let a component of order m have q eligible pairs and t productive triples with t positive. Then m + t ≤ q + 2 + floor(t/4). Lift each productive triple to a triangle on the component support. Its edges have multiplicity at most two. After the connectivity-preserving deletions the two eligible roots still cover the graph, which therefore has at least m−2 edges."),
            Entry("violating_component_order_le", "Core size from eleven through thirty-four",
                "For ambient order 11 ≤ n ≤ 34, a subcubic complement component satisfying x² < (n choose 2)y has at most nine vertices, and at most eight when 12 ≤ n. Here x and y are the rank-three and rank-four component contributions. This combines both incidence lower bounds, the deletion bound, and the checked arithmetic."),
            Entry("small_violating_component", "The finite catalog scope",
                "For any ambient order n ≤ 34 in a subcubic complement, a component satisfying x² < (n choose 2)y has at most ten vertices. At n ≤ 10 the ambient order bounds the component directly."),
            Entry("order35_minimum_of_small_component_bound", "Minimum conditional on the finite component scores",
                "If every component of order at most ten satisfies (n choose 2)y ≤ x² for ambient orders 5 ≤ n < 35 in subcubic complements, then 35 is the least order with a strict ordinary zero-forcing log-concavity failure. The remaining finite inputs are catalog coverage, transport of the component contributions, and the scores."))));

    private static DocumentBlock Entry(string selector, string title, string body) =>
        Describe.Lean(
            DescribeId.Create(selector.Replace('_', '-')),
            DeclarationHandle.Create(Owner + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))),
            DescribeRole.Theorem);
}
