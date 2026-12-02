using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CayleyDigraph;

internal sealed class CayleyDigraphSubdivisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CayleyDigraph/Subdivision.";

    private static DocumentBlock.Describe DescribeDeclaration(
        string id, string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A loopless strongly connected Cayley subdivision. For finite groups and distinct label lengths, "
        + "it gives a finite digraph whose automorphisms are precisely left translations.",
        H("A subdivided Cayley digraph"), Blocks(
            Paragraph(Text(
                "Frucht's graph realization theorem gives classical existence for finite groups. "
                + "This construction keeps each path and position explicit so later weighted "
                + "constructions for Question 43 can assign weights to individual arrows. "
                + "See R. Frucht, Herstellung von Graphen mit vorgegebener abstrakter Gruppe, "
                + "Compositio Mathematica 6 (1939), 239–250. "
                + "https://www.numdam.org/item/CM_1939__6__239_0/")),
            DescribeDeclaration("path-adjacency", "adj", "Arrows on the subdivided paths",
                "The length function c assigns a natural number to each label in Option H. "
                + "The extra label none has value 1 and some h has value h. "
                + "Thus none and some 1 are distinct labels even for the trivial group. "
                + "The vertex type has one core vertex for each g in H. For every g and label l, "
                + "the path to the core at g times the value of l has c(l) + 1 internal vertices. "
                + "An arrow from the core at g enters at position c(l). At each positive position "
                + "the only arrow decreases the position by one. At position zero the only "
                + "arrow goes to the target core. The vertex type is finite when H is finite.",
                DescribeRole.Definition),
            DescribeDeclaration("loopless", "adj_irrefl", "Looplessness",
                "Multiplication and an identity value suffice to define the arrows and prove looplessness. "
                + "Arrows between the core and the internal vertices change vertex kind. "
                + "An arrow between internal vertices strictly decreases the position."),
            DescribeDeclaration("strong-connectivity", "stronglyConnected", "Strong connectivity",
                "First take an actual outgoing arrow. From a core, enter the path labeled none. "
                + "From an internal vertex, take its unique successor. "
                + "From there an internal vertex can reach its target core along the remaining arrows. "
                + "To travel from the core at g to the core at h, take the path labeled some (g⁻¹h). "
                + "To reach an internal target, enter its path from its starting core and "
                + "stop at its position. Together with the first arrow this gives a positive-length "
                + "directed walk for every ordered pair of vertices, including a return to the starting vertex."),
            DescribeDeclaration("left-translation-equivalence", "autEquiv", "All automorphisms",
                "Assume c is injective. For finite H, taking the natural-number index from "
                + "Fintype.equivFin on Option H gives consecutive values of c and hence consecutive path lengths. "
                + "Every core has at least two distinct successors and every internal vertex has one. "
                + "An automorphism preserves the first time a path from an internal vertex hits a "
                + "vertex with two distinct successors. At the first internal vertex this time "
                + "is c(l) + 1, which identifies the label. The unique successors then determine "
                + "every subsequent image. If f is the resulting permutation of the cores, "
                + "the target of the path labeled some h gives f(gh) = f(g)h. In particular "
                + "f(g) = f(1)g. Left translation changes the starting group element at every "
                + "vertex and preserves the label and position. The map taking a group element "
                + "to this translation is a multiplicative equivalence from H to the group of "
                + "permutations preserving adjacency in both directions. Its inverse reads the "
                + "image of the core at 1.",
                DescribeRole.Definition)),
        []));
}
