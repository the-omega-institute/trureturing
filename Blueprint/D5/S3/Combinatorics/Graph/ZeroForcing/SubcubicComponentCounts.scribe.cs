using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicComponentCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/kishore2026zeroforcing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complement component contributes its internal successful sets and the outside extensions of its eligible residues.",
        H("White counts by complement component"),
        Blocks(
            Entry("internal", "Internal successful sets", DescribeRole.Definition,
                "In the ambient graph Hᶜ, a white set W is successful if its initial blue complement V ∖ W can turn every vertex blue by ordinary zero forcing. At each step a blue vertex colors its unique white neighbor blue. An internal successful set of rank k is such a set W of size k contained in the specified connected component of H."),
            Entry("extendible", "Internal successful sets with a common complement neighbor", DescribeRole.Definition,
                "An extendible set is an internal successful white set whose vertices have a common neighbor in H. At rank two these are the eligible pairs."),
            Entry("component_count_succ", "The exact contribution of a component", DescribeRole.Theorem,
                "At rank k plus one with k at least two, the contribution equals the internal count plus the number of extendible sets of size k times the number of outside vertices. Each outside extension recovers its residue by intersecting with the component. Conversely the residue of a first force lies in the contributing component. Every outside vertex is a valid target from a common neighbor of the residue."),
            Entry("mem_productive", "Productive triples in a subcubic complement", DescribeRole.Theorem,
                "The extendible triples are exactly the successful internal triples that constitute the full complement neighborhood of a vertex."),
            Entry("mem_internal_one", "Singletons initialize the internal count", DescribeRole.Theorem,
                "At ambient order at least five and complement maximum degree at most three, every vertex of the component gives a successful singleton."),
            Entry("mem_internal_succ", "Internal extensions use internal sources", DescribeRole.Theorem,
                "After the singleton stage, an internal set can be constructed from an internal successful residue and a legal first force whose source and target both belong to the component."),
            Entry("mem_internal_pair", "Successful internal pairs", DescribeRole.Theorem,
                "Let H be subcubic and have order at least five. A white set is a successful internal pair for a component C of H exactly when it consists of two distinct vertices of C and an initially blue vertex of C outside the pair is adjacent in H to exactly one of them. That vertex forces the other member in Hᶜ, and the remaining singleton succeeds. This localizes the distinguishing-source argument in Kishore, §2, to one complement component."),
            Entry("productive_center_unique", "A productive triple has a unique center", DescribeRole.Theorem,
                "In a subcubic H, a successful white pair has at most two common H-neighbors by the twin argument in Kishore, §2, Lemma 3. With two common H-neighbors for a successful white triple, the first force on the triple would supply a third common neighbor for its retained pair. Hence a productive triple has a unique center."),
            Entry("quadruples_le", "An upper bound for component quadruples", DescribeRole.Theorem,
                "For subcubic H, the rank-four contribution of a component is at most (n−4)t, where n is the ambient order and t counts productive triples internal to that component. This is the component form of the quadruple bound in Kishore, §2, Lemma 3. The first force leaves a productive triple, and its target lies outside that triple and its unique center."),
            Entry("productive_le_order", "Productive triples are bounded by component order", DescribeRole.Theorem,
                "In a subcubic H, each productive triple is the full H-neighborhood of a center inside its component. Distinct triples have distinct centers, giving the component-order bound."),
            Entry("productive_pair_bounds", "Multiplicity bounds for pairs in productive triples", DescribeRole.Theorem,
                "For one component of a subcubic H, each productive triple contains three pairs and each such pair occurs in at most two productive triples by Kishore, §2, Lemma 3. Thus 3t ≤ 2s for t productive triples and s distinct pairs in them. Every such pair is eligible by heredity of success and the common neighbor supplied by the center."),
            Entry("productive_incidence", "Lower bound from productive-pair incidences", DescribeRole.Theorem,
                "For subcubic H of ambient order n ≥ 5, fix one component with s productive pairs, t productive triples, and rank-three contribution x. The component adaptation of Kishore, §2, Lemma 4(1), gives (n−4)s + 3t ≤ 3x. Each productive pair extends to a successful triple by every vertex outside the pair and an associated productive center, and a pair in two productive triples admits every extension outside the pair. Each extension contributes to the fixed component because it contains the pair."),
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
