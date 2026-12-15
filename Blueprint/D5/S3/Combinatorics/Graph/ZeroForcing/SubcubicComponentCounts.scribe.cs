using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicComponentCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/kishore2026zeroforcing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complement component contributes its internal successful sets and the outside extensions of its eligible residues.",
        H("White counts by complement component"),
        Blocks(
            Entry("internal", "Internal successful sets", DescribeRole.Definition,
                "Count successful white sets entirely contained in the component, using ordinary zero forcing in the ambient graph."),
            Entry("extendible", "Internal successful sets with a common complement neighbor", DescribeRole.Definition,
                "An extendible set forces in the ambient graph and has a common neighbor in the complement. At rank two these are the eligible pairs."),
            Entry("component_count_succ", "The exact contribution of a component", DescribeRole.Theorem,
                "At rank k plus one with k at least two, the contribution equals the internal count plus the number of extendible sets of size k times the number of outside vertices. Each outside extension recovers its residue by intersecting with the component. Conversely the residue of a first force lies in the contributing component. Every outside vertex is a valid target from a common neighbor of the residue."),
            Entry("mem_productive", "Productive triples in a subcubic complement", DescribeRole.Theorem,
                "The extendible triples are exactly the successful internal triples that constitute the full complement neighborhood of a vertex."))));

    private static DocumentBlock Entry(string name, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("subcubic-component-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);
}
