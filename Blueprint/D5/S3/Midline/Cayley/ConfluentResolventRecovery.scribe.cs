using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class ConfluentResolventRecoveryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/ConfluentResolventRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Single-node confluent spectral recovery with local nonvanishing conditions",
        H("Recovering a spectrum from inverse-power traces at one shift"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("single-node-stationary-jet-recovery"),
                DeclarationHandle.Create(Module + "eq_of_stationary_jets_at"),
                H("Two leading coefficients and n-1 stationary jets determine the polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let n be a natural number, let P and Q be real polynomials of degree at most n, and fix any real node a. All index subtractions are truncated at zero. " +
                    "Suppose their coefficients of powers n and n-1 agree, P(a) is nonzero, and the derivative of P of order n-1 is nonzero at a. " +
                    "For n at least two, suppose every derivative of Q'P-QP' of orders zero through n-2 vanishes at a. Then P equals Q. For n zero or one, the jet condition is empty and the two coefficients already give equality. " +
                    "There is no restriction on the root locations of either polynomial and no nonvanishing condition on Q(a). Positivity of intermediate derivatives is unnecessary.")),
                    Paragraph(Text(
                    "For n at least two, put H=Q-P and r=n-1. The leading coefficients cancel, so H has degree less than r. Set c=H(a)/P(a) and D=H-cP. " +
                    "Then D(a)=0 and D'P-DP'=H'P-HP'. If a nonzero D has a root of multiplicity k at a, its derivative has multiplicity k-1. " +
                    "When k is at most r, divisibility of the stationary expression by (X-a) to power r implies divisibility of D'P by (X-a) to power k. " +
                    "Since P(a) is nonzero, this forces the same divisibility for D', a contradiction. Thus D vanishes to order at least r+1. " +
                    "Its derivative of order r vanishes at a; the corresponding derivative of H is identically zero, so c times the derivative of P of order r is zero. " +
                    "The latter derivative is nonzero at a, giving c=0. The resulting order of vanishing of H exceeds its degree, hence H is zero. " +
                    "The derivative-to-divisibility correspondence is classical repeated-node Hermite interpolation; see Carl de Boor, Divided Differences, Surveys in Approximation Theory 1 (2005), Proposition 7 and equation (9), arXiv:math/0502036."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For n at least one and monic P of degree n with coefficient tau at power n-1, its derivative of order n-1 at a is (n-1)! times (n a+tau). " +
                "The second local condition therefore excludes exactly the node a=-tau/n. It can be checked using the already known trace coefficient.")),
            Paragraph(Text(
                "For n at least two and an n-dimensional positive semidefinite Hermitian operator G, take P(t)=det(tI+G), the product of t+lambda over all eigenvalue copies, and take a positive shift a. " +
                "P(a) and its derivative of order n-1 are strictly positive, even for zero or repeated eigenvalues. The coefficient of power n is one and that of power n-1 is the ordinary trace. " +
                "Writing F=P'/P gives the derivative of order q of F at a as (-1) to power q times q! times Tr((G+aI) to power -(q+1)). " +
                "At a node where P and Q are nonzero, equality of these F derivatives for q from zero through n-2 is equivalent to the stationary jets in the theorem, because F_Q-F_P=(Q'P-QP')/(PQ). " +
                "Consequently dimension, ordinary trace, and inverse-power traces of orders one through n-1 at one positive shift recover the characteristic polynomial. " +
                "Every eigenvalue copy has weight one. Arbitrary cyclic-vector residues describe a different observation model.")),
            Paragraph(Text(
                "The diagonal real resolvent Gram is Tr((G+aI) to power -2)=-F'(a). It supplies a derivative observation in addition to F(a). " +
                "For the chiral Weyl function m(z)=zF(-z squared), the Pick diagonal at i sqrt(a) equals F(a), so this Pick reading alone does not supply F'(a). " +
                "The change of variable t=-z squared and the multiplier z are locally invertible at i sqrt(a). The Cayley function S=(m-i)/(m+i) also preserves local jet equality there. " +
                "These local correspondences identify normalized Weyl and scattering jets; raw Hermite-Biehler amplitudes carry an additional normalization.")),
            Paragraph(Text(
                "For Alpoge's finite theta lift T, the relevant positive operator is T adjoint composed with T in the specified source Petersson and target class-sum metrics. " +
                "The class sum divides each class contribution by its automorphism-group order. The declarations inner_singleLift, coe_adjoint_singleLift, and exists_adjoint_singleLift_comp_eq in New/Determinant/Norms/AdjointThetaLift identify that adjoint and retain the full multiplier c times twistFactor in the Rallis operator. " +
                "The nonzero complex number c cannot be replaced by a positive real scalar without further proof. The p-adic gauge bound Kernel.raises and the integral conjugate-growth bounds of IsModKernelScale are distinct from complex Gram positivity.")),
            Paragraph(Text(
                "Under the standard-space, Harish-Chandra parameter, common-level and finite-order character hypotheses of classSum_gramForm_eq_mul_petersson in Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic, " +
                "the target class-sum metric is rho times the Petersson metric, where rho is the positive level index times the weight-space dimension. With the source metric fixed, G_Pet=G_class/rho. " +
                "The derivative of order q of F_Pet at a is rho to power q+1 times the derivative of order q of F_class at rho a. " +
                "Thus each inverse-power reading retains its own metric factor. In a coprime real presentation m=B/A, E=B+iA gives E sharp divided by E equal to the Cayley function. " +
                "This finite dictionary does not identify a theta spectrum with the arithmetic zeta divisor or supply a completed-zeta limiting identity. No RH premise is used.")))));
}
