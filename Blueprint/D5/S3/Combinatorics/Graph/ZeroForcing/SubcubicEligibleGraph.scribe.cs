using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicEligibleGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eligible pair joins nontwins with a common neighbor in the complement.",
        H("Connected components of the eligible pair graph"),
        Blocks(
            Entry("adj_iff_mem_extendible", "Edges are the extendible pairs",
                "For a subcubic complement of ambient order at least five, the eligible graph on the support of a complement component joins exactly the pairs in the component’s extendible family at rank two. Singleton viability permits the ordinary zero-forcing criterion by distinguishing sources."),
            Entry("eligible_two_roots", "Two roots cover the eligible graph",
                "If the eligible graph has an edge, there are two roots such that each vertex is reachable from one of them in the eligible graph. A common neighbor and a distinguishing neighbor of an eligible pair furnish two adjacent complement roots with eligible neighbors. A two-edge complement walk preserves eligible reachability because a twin inherits the eligible neighbors of its twin. Induction on the complement walks from the roots then gives the cover."),
            Entry("eligible_components_le_two", "At most two eligible components",
                "For any complement graph and any one of its connected components, the eligible graph on that component has at most two connected components if it contains an edge. The connected components are represented by the two roots."))));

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
