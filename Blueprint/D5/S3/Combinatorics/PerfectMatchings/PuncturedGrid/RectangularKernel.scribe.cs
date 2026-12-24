using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class RectangularKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The zero-padded path recurrence identifies the binary rectangular adjacency kernel at shifted gcd two.",
        H("Binary rectangular adjacency at shifted gcd two"),
        Blocks(
            Node("path-end", "Binary adjacency of a path", "pathEnd",
                "For a path with q vertices indexed by Fin q, take the linear endomorphism on functions into "
                + "the field with two elements given by multiplication by the path adjacency matrix.",
                DescribeRole.Definition),
            Node("path-pad", "A path vector with zero boundary values", "pathPad",
                "At a natural position b between one and q inclusive, return the coordinate of the vector at "
                + "zero-based index b − 1. Return zero at every other position.",
                DescribeRole.Definition),
            Node("path-pad-zero", "Path padding at the left boundary", "pathPad_zero",
                "For every vector on Fin q, its one-based zero padding at natural position zero is zero.",
                DescribeRole.Theorem),
            Node("path-pad-succ", "Path padding on the path", "pathPad_succ",
                "For every vector on Fin q and every index i in Fin q, evaluating its padding at position i.val "
                + "+ 1 returns the value of the vector at i.",
                DescribeRole.Theorem),
            Node("path-pad-boundary", "Path padding at the right boundary", "pathPad_boundary",
                "For every vector on Fin q, its zero padding at position q + 1 is zero.",
                DescribeRole.Theorem),
            Node("path-end-apply", "The path operator reads two neighboring values", "pathEnd_apply",
                "At a zero-based index i in Fin q, pathEnd q applied to a binary vector equals the sum of its "
                + "padded values at positions i.val and i.val + 2.",
                DescribeRole.Theorem),
            Node("grid-end", "Binary adjacency of the full rectangle", "gridEnd",
                "For dimensions p and q, multiply a binary function on Fin p times Fin q by the adjacency "
                + "matrix of the Cartesian product of the two paths.",
                DescribeRole.Definition),
            Node("grid-end-apply", "Rectangular adjacency separates by coordinate", "gridEnd_apply",
                "At each pair (i, j), gridEnd applied to a binary grid function is the sum of pathEnd p on the "
                + "section with j fixed, evaluated at i, and pathEnd q on the section with i fixed, evaluated at "
                + "j.",
                DescribeRole.Theorem),
            Node("grid-odd-odd", "Indicator of odd one-based face coordinates", "gridOddOdd",
                "For a pair of face indices, this binary vector is the product of the indicators that the first "
                + "and second indices are odd in one-based coordinates.",
                DescribeRole.Definition),
            Node("grid-odd-odd-apply", "Pointwise values of the odd-coordinate indicator", "gridOddOdd_apply",
                "At any (i, j) in Fin p times Fin q, the value is one if i.val + 1 and j.val + 1 are both odd, "
                + "and zero otherwise.",
                DescribeRole.Theorem),
            Node("grid-odd-odd-ne-zero", "The indicator is nonzero in a nonempty rectangle", "gridOddOdd_ne_zero",
                "For positive p and positive q, the odd-coordinate indicator is nonzero. Its value at the first "
                + "face in both coordinates is one.",
                DescribeRole.Theorem),
            Node("grid-end-odd-odd", "Odd side lengths give a kernel vector", "gridEnd_oddOdd",
                "If p and q are both odd, gridEnd p q maps gridOddOdd p q to zero. In each path direction the "
                + "two neighboring indicator values sum to zero with the specified padding.",
                DescribeRole.Theorem),
            Node("grid-end-apply-eq-zero-iff", "The full kernel at shifted gcd two", "gridEnd_apply_eq_zero_iff",
                "If the gcd of p + 1 and q + 1 equals two, a binary function on Fin p times Fin q is killed by "
                + "gridEnd p q exactly when it is a scalar multiple of gridOddOdd p q over the field with two "
                + "elements.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
