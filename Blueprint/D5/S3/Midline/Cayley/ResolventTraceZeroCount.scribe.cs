using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class ResolventTraceZeroCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/ResolventTraceZeroCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A degree-uniform stationary-ratio bound recovers finite spectral polynomials from ordinary resolvent-trace samples without an RH assumption.",
        H("Finite spectral identification by logarithmic derivatives"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("resolvent-stationary-ratio-cardinality"),
                DeclarationHandle.Create(Module + "stationary_card_le"),
                H("A stationary ratio has at most the numerator degree in positive zeros"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let H be a nonzero real polynomial of degree m, and let P be a real polynomial. Assume P and its derivatives through order m+1 are strictly positive for every positive argument. " +
                    "Any finite set of distinct positive zeros of H'P-HP' then has at most m elements. These are precisely the stationary points of H/P on the positive half-line. " +
                    "For m=0 the expression equals -HP' and cannot vanish. For positive m, set A=H-PH'/P'. Its derivative is -P times the derivative of H'/P'. " +
                    "Rolle's theorem between zeros of A gives interleaving stationary points for H'/P'. The numerator degree drops by one and the denominator derivative hypotheses descend by one. " +
                    "Induction bounds the interleaving set, and the finite-set interleaving inequality bounds the original set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("resolvent-log-derivative-sample-recovery"),
                DeclarationHandle.Create(Module + "eq_of_log_derivative_samples"),
                H("Leading coefficient, trace coefficient and n-1 samples determine the polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let n be at least two. Let P and Q be real polynomials of degree at most n, with equal coefficients of powers n and n-1. " +
                    "Assume that P and its derivatives through order n-1 are strictly positive on the positive half-line. Let s contain at least n-1 distinct positive real arguments. " +
                    "If P'/P and Q'/Q agree at every argument in s, then P equals Q. No sign or root hypothesis is imposed on Q. " +
                    "At a sampled argument, Q cannot vanish: totalized division would make Q'/Q zero, whereas P'/P is positive. Cross multiplication therefore makes each sample a zero of H'P-HP', where H=Q-P. " +
                    "The two equal coefficients give degree H at most n-2. The stationary-ratio bound contradicts n-1 samples unless H is zero."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For a positive semidefinite Hermitian operator G of known finite dimension n, the shifted determinant polynomial is P(t)=det(tI+G), the product of t+lambda over all eigenvalue copies. " +
                "Its derivatives through order n are strictly positive at positive t, even when some eigenvalues vanish or repeat. The leading coefficient is one, the next coefficient is the ordinary trace, and P'(t)/P(t) is Tr((G+tI) inverse). " +
                "Thus known dimension, ordinary trace and n-1 distinct positive ordinary resolvent-trace samples determine the shifted determinant polynomial. An inverse trace at zero requires an invertible operator. " +
                "These identifications explain the finite spectral application; they do not identify any operator with an arithmetic zero divisor.")),
            Paragraph(Text(
                "For a finite map T with source dimension n at least two and G=T adjoint composed with T, the chiral self-adjoint operator D has off-diagonal blocks T and its adjoint. " +
                "Use the resolvent convention (D-zI) inverse and sum its source-block scalar Weyl functions over an orthonormal source basis. The result is m(z)=z Tr((G-z squared I) inverse), so m(i sqrt(t))=i sqrt(t) P'(t)/P(t) for positive t. " +
                "Consequently the same finite polynomial recovery follows from n-1 such Weyl samples when dimension and ordinary trace are known. The Cayley scattering ratio S=(m-i)/(m+i) preserves these sampled data. " +
                "In a coprime real polynomial presentation m=B/A, the Hermite-Biehler function E=B+iA satisfies E sharp divided by E equals S. These identities retain the source trace and its unit counting weights.")),
            Paragraph(Text(
                "For a theta lift T in its original Hermitian metrics, G=T adjoint composed with T is positive semidefinite. Summing resolvent expectations over an orthonormal source basis gives the ordinary trace used here. " +
                "A general cyclic port supplies weighted spectral residues instead of one unit per eigenvalue copy, so the cyclic-port two-sample countermodel does not contradict this recovery theorem. " +
                "Alpoge's adjoint theta identity retains the automorphism masses and the full complex Rallis scalar; positivity cannot be transferred to a differently normalized arithmetic operator without a sign and metric comparison. " +
                "An independent arithmetic spectral construction and a controlled limiting identity with the required completed-zeta logarithmic derivative remain additional obligations.")))));
}
