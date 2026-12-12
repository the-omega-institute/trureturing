using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerFinitePartDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict increase and a finite logarithmic part for the symmetric Cauchy corner.",
        H("The logarithmic finite part of the symmetric Cauchy corner"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-finite-part"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part"),
            H("Integrated increment, strict growth, and convergence"),
            StatementSource.FromLean(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On complex Lebesgue L² of the real line, Cᵣ has kernel "
                    + "1/(1 − i(x + y)) on (0, r) × (0, r) and zero elsewhere. "
                    + "The centered norm F(r) subtracts ½ log(1 + 2r) from the full "
                    + "trace norm of Cᵣ. Its increment from r to R is at least the "
                    + "integral of h(x) = 1/√(1 + 4x²) − 1/(1 + 2x). The statement "
                    + "includes the zero corner and the finite limit in [0, √2].")),
                Paragraph(Text(
                    "The projections onto (0, r) and (r, R) give a lower bound on "
                    + "the full trace norm by the sum of the two compressed norms. "
                    + "For the second block, multiply by the phase of 1 − 2ix. "
                    + "The rotated Laplace factorization identifies the weighted "
                    + "operator as a product of two Hilbert–Schmidt factors. "
                    + "Real polarization of the squared column sums makes its real "
                    + "trace an integral of the mixed features. Scalar Fubini and "
                    + "the pointwise feature identity give the reciprocal diagonal "
                    + "modulus as the shell density. Trace duality then gives the "
                    + "shell norm bound.")),
                Paragraph(Text(
                    "Subtracting the integral of 1/(1 + 2x) gives the centered "
                    + "increment. The density difference is positive for x > 0, "
                    + "so strict growth also holds from r = 0. The symmetric square "
                    + "comparison bounds the increasing centered norm above by √2.")),
                Paragraph(Text(
                    "The source-equivalence registration observes the centered norm "
                    + "as a function of radius in the limit clause. Shifting this "
                    + "observed function by 3 moves its unique limit above √2 "
                    + "and violates the registered law.")),
                Paragraph(Text("Proof source "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132"))),
            DescribeRole.Theorem))));
}
