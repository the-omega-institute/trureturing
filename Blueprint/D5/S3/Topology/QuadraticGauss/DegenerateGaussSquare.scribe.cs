using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuadraticGauss;

internal sealed class DegenerateGaussSquareDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square and vanishing of degenerate finite quadratic Gauss sums.",
        H("Degenerate quadratic Gauss sums"),
        Blocks(
            Paragraph(Text("Let H be a finite abelian group, B a symmetric character pairing, and q a quadratic phase taking values of square one in a field of characteristic zero. The radical consists of the elements a for which B(a) is the trivial character.")),
            Entry("gauss-square-radical", "response_sq_eq_card_mul_radical_sum", "Gauss square on the polar radical",
                "Completing the square expresses the square of the zero-background response as the sum of all marked responses. Exchanging the two finite sums and using character orthogonality gives the group order times the phase sum over the radical."),
            Entry("gauss-square-trivial-radical", "response_sq_of_radical_trivial", "Square when the radical phase is trivial",
                "If the phase is one at every radical element, its squared Gauss sum is the product of the group order and the radical order."),
            Entry("gauss-radical-vanishing", "response_zero_iff_exists_radical_phase", "Exact Gauss vanishing criterion",
                "A nontrivial phase on a radical element gives a translation which multiplies the Gauss sum by that phase, forcing vanishing. If the phase is trivial on the radical, the square is nonzero in characteristic zero."),
            Paragraph(Text("For the E8 lattice reduced modulo two, the contraction Gram operator of an integral exterior four-form and its Hodge complement give two quadratic phases whose radicals are the kernels of M and M+I. Their Gauss squares give simultaneous parity constraints on root energies. Applying this finite-group identity to that lattice requires the separate integral lattice and root-class bijection. The present theorems supply the degenerate Gauss identity used in that argument, including the vanishing cases.")))));

    private static DocumentBlock.Describe Entry(string id, string declaration, string title, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
