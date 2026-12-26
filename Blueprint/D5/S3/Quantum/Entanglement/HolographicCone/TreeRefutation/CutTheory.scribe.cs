using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation;

internal sealed class CutTheoryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Canonical minimum cuts",
        H("Canonical minimum cuts"),
        Blocks(
            Paragraph(Text(
                "Smallest minimizing cuts are monotone in the coalition and disjoint for disjoint coalitions."
                + " Equality in cut inequalities constrains their sides and the edges between them."
                + " When the entropy of each pair of distinct colors equals the sum of their singleton entropies,"
                + " an active bulk component touches a set of included boundary colors with positive gain."
                + " In an acyclic positive support, a simple path that is either empty or whose penultimate vertex"
                + " lies outside a second simple path in that component extends by concatenation to a simple path without backtracking.")))));
}
