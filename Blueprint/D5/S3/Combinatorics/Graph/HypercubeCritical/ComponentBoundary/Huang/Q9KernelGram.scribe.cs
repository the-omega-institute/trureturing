using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9KernelGramDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Gram constraint for the signed nine-cube kernel",
        H("Orthogonality and distances across a cut"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-huang-self-adjoint"),
                DeclarationHandle.Create(Module + ".weightedAction_self_adjoint"),
                H("The signed action is self-adjoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each coordinate flip reverses its own edge and preserves the edge sign. "
                    + "Reindexing the sum by that involution moves the weighted action "
                    + "from one argument of the coordinate pairing to the other."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-kernel-pairing-cut"),
                DeclarationHandle.Create(Module + ".kernel_pairing_cut"),
                H("The two parts of the Gram pairing sum to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The signed half-flip expresses a kernel word as an image when "
                    + "its coordinate has nonzero weight. Self-adjointness then "
                    + "annihilates the pairing against any other kernel word. "
                    + "For rooted even words, choosing the rank-four sites gives "
                    + "the quartet pairing from the pair and origin data."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-kernel-hamming-cut"),
                DeclarationHandle.Create(Module + ".kernel_hamming_cut"),
                H("The disagreement counts have opposite residues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Over the three-element field the square of every nonzero "
                    + "difference is one. The Gram identity applied to the difference "
                    + "of the words yields the complementary Hamming counts modulo three."))),
                DescribeRole.Theorem)),
        []));
}
