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
                "The extendible triples are exactly the successful internal triples that constitute the full complement neighborhood of a vertex."),
            Entry("mem_internal_one", "Singletons initialize the internal count", DescribeRole.Theorem,
                "At ambient order at least five and complement maximum degree at most three, every vertex of the component gives a successful singleton."),
            Entry("mem_internal_succ", "Internal extensions use internal sources", DescribeRole.Theorem,
                "After the singleton stage, an internal set can be constructed from an internal successful residue and a legal first force whose source and target both belong to the component."),
            Entry("mem_internal_pair", "Successful internal pairs", DescribeRole.Theorem,
                "At ambient order at least five, a pair is successful precisely when a source from its component sees exactly one of its vertices in the complement."),
            Entry("productive_center_unique", "A productive triple has a unique center", DescribeRole.Theorem,
                "A successful pair has at most two common complement neighbors. With two centers for a productive triple, the first force on that triple would supply a third common neighbor for its retained pair."),
            Entry("quadruples_le", "An upper bound for component quadruples", DescribeRole.Theorem,
                "Each contributing quadruple is a productive triple plus a target outside the triple and its unique center. The number of possible targets is the ambient order minus four."),
            Entry("productive_le_order", "Productive triples are bounded by component order", DescribeRole.Theorem,
                "Every productive triple is the full neighborhood of one of the component vertices."),
            Entry("productive_pair_bounds", "Multiplicity bounds for pairs in productive triples", DescribeRole.Theorem,
                "Each productive triple contains three pairs, and an eligible pair belongs to at most two productive triples. Every productive pair is eligible."),
            Entry("productive_incidence", "Lower bound from productive-pair incidences", DescribeRole.Theorem,
                "Each productive pair extends to a successful triple by every vertex outside the pair and an associated productive center. A pair in two productive triples admits every extension outside the pair. Double-counting the incidences with successful triples gives the lower bound."),
            Entry("localFamily", "Successful sets on the component graph", DescribeRole.Definition,
                "Start from all singletons and apply the internal first-force rule on the component graph. The parameter k indexes sets of size k plus one."),
            Entry("localResidues", "Local sets with an outside extension", DescribeRole.Definition,
                "Filter the local successful sets by the existence of a common neighbor in the component graph."),
            Entry("component_count_of_iso", "Exact component counts from an isomorphic graph", DescribeRole.Theorem,
                "At ambient order at least five and complement maximum degree at most three, the component contribution at rank k plus two equals its isomorphic graph's local count plus its local residue count at rank k plus one times the number of outside vertices. Here k is at least one. The isomorphism preserves the internal first-force rule and common-neighbor condition. A nonempty internal set has all its common neighbors inside the same component."),
            Entry("order35_minimum_of_component_bound", "Conditional minimum at order 35", DescribeRole.Theorem,
                "If every complement component passes the rank-three score test at ambient orders five through 34, then 35 is the least order with a strict failure. The conclusion uses the order-35 witness and the separate low-order and rank exclusions."))));

    private static DocumentBlock Entry(string name, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("subcubic-component-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);
}
