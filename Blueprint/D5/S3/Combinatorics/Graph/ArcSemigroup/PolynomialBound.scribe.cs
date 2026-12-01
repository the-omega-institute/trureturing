using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ArcSemigroup;

internal sealed class PolynomialBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound";
    private static readonly LibraryNoteRef Cameron = LibraryNoteRef.Create("D5/L/GraphInvariants/cameron2017arcsemigroups");
    private static readonly LibraryNoteRef Nebel = LibraryNoteRef.Create("D5/L/GraphInvariants/nebel2024directedpebbles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arc-generated transformations admit polynomial word compression given the directed labeled-pebble bound.",
        H("Conditional polynomial arc-word length bound"),
        Blocks(
            Definition("counted-walk", "Walk", "Walk length",
                "A directed walk for a binary relation has endpoints and an exact natural length. It starts with the zero-length identity walk and may append one relation step."),
            Definition("arc-map", "arcMap", "Arc transformation",
                "The arc map sends its source to its destination and fixes every other vertex."),
            Definition("hole-step", "HoleStep", "Labeled hole move",
                "A legal arc has an occupied source and an unoccupied target. The new placement is the arc map composed with the old placement. On an injective placement, exactly one identified label moves."),
            Describe.Lean(DescribeId.Create("directed-pebble-bound"), DeclarationHandle.Create(Module + ".PebbleBound"),
                H("Uniform directed pebble hypothesis"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Nebel),
                Blocks(Paragraph(Text("For a natural constant C, quantify over finite vertex and label types, a loopless digraph with directed reachability between every ordered pair of vertices, and initial and target placements. The initial placement must be injective and the target must be reachable by labeled hole moves. The required walk has the same endpoints and length at most C times the fifth power of the vertex count. Lemma 6 and its following paragraph in Nebel's author manuscript give the published bound. Empty and full placements have only the original state reachable. The bound is an explicit premise in Lean."))),
                DescribeRole.Definition),
            Definition("legal-arc", "Arc", "Legal arc", "An arc records a source, a destination, adjacency in the given graph and inequality of its endpoints."),
            Definition("word-evaluation", "evalFrom", "Word evaluation", "Starting from a full map on vertices, traverse the list of arcs in order and postcompose each successive arc transformation."),
            Definition("generated-map", "Generated", "Generated transformation", "A transformation is generated when a nonempty list of legal arcs evaluates from the identity to that full map."),
            Describe.Lean(DescribeId.Create("polynomial-word-bound"), DeclarationHandle.Create(Module + ".polynomial_word_bound"),
                H("Conditional seventh-power bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Cameron, Nebel),
                Blocks(
                    Paragraph(Text("Fix a natural C satisfying PebbleBound C. For every finite vertex type of cardinal n at least two, every loopless digraph and every generated transformation f, there exists a nonempty word of legal arcs evaluating exactly to f and of length at most (C+1)n⁷.")),
                    Paragraph(Text("The proof names a block by its initially occupied vertex. Surjectivity of the map from original inputs to these names transports every endpoint equality back to the full transformation. Vertices having equal directed ancestor sets form the strongly connected components. Mutual reachability restricts to the induced graph because no directed path can leave such a component and then return.")),
                    Paragraph(Text("A hole-only segment internal to components preserves every label's component. Project its walk to the labels in each component, apply the pebble hypothesis to that component's induced graph, and patch each replacement on the disjoint label sets. The sum of the fifth powers of component orders is at most n⁵, since each term s⁵ is at most n⁴s and the orders sum to n.")),
                    Paragraph(Text("The event potential is the number of lost image sites plus the sum, over original labels, of the cardinalities of the ancestor sets of their current positions. Every effective cross-component move strictly increases this sum, every merger strictly increases the rank deficit, and internal hole steps preserve the potential. The deficit and sum are individually monotone. From the identity the potential is at least n, and at every transformation it is at most n²+n−1. There are at most n²−1 events. Compress each intervening global internal segment, retaining the event steps, for length at most n²(Cn⁵+1) ≤ (C+1)n⁷. A nonempty original word has rank less than n, so its equal replacement has positive length."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-polynomial-question"), DeclarationHandle.Create(Module + ".PolynomialWordLength"),
                H("Original uniform question"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Cameron),
                Blocks(Paragraph(Text("There exist universal positive natural C and c such that for each n at least two, each loopless digraph on Fin n, and each generated map, some nonempty word evaluates to that map and has length at most C times n to the power c. This is Cameron et al., arXiv §3 Problem 1 and journal §4 Conjecture 4.3."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("conditional-polynomial-resolution"), DeclarationHandle.Create(Module + ".result"),
                H("Exact conditional implication"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Cameron, Nebel),
                Blocks(
                    Paragraph(Text("Existence of a uniform PebbleBound C implies PolynomialWordLength, with exponent seven and constant C+1. An unconditional Lean proof still requires a proof of the directed pebble bound.")),
                    Paragraph(Text("The problem dossier gives an O(n⁶) argument using Nebel’s published Lemma 6. It splits the word separately at the events incident to each strongly connected component, giving at most 3n local intervals per component. Compressing each interval in a component of order s costs at most Ks⁵ moves for one uniform constant K. Summing over the components and replaying the retained events gives the sixth-power bound."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);
}
