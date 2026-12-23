using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Virasoro;

internal sealed class ZeroChargeRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Virasoro/ZeroChargeRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Zero-central-charge Virasoro rigidity on an algebraic pre-Hilbert core.",
        H("Zero-Charge Virasoro Rigidity"),
        Blocks(
            Describe.Lean(DescribeId.Create("zero-charge-virasoro-modes-vanish"),
                DeclarationHandle.Create(Prefix + "modes_vanish"),
                H("All integer modes vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let V be any complex normed inner product space, which need not be complete. Let D(n) be complex linear endomorphisms of V for every integer n. Assume pointwise opposite-mode adjoints, inner(D(n)u,v) = inner(u,D(-n)v), and the pointwise zero-central-charge bracket D(i)D(j)u - D(j)D(i)u = (i-j)D(i+j)u. For each u, assume there is an integer N(u) such that D(n)u = 0 for every integer n at least N(u). Then D(n)u = 0 for every integer n and every u. V itself is the common invariant algebraic core; there is no assumption of completeness, a vacuum, point spectrum, irreducibility, or finite-dimensional energy multiplicities.")),
                    Paragraph(Text("For a fixed u and any sufficiently large positive integer k, D(k)u and D(2k)u vanish. Put a = Re inner(u,D(0)u) and b = norm(D(0)u)^2, with the inner product linear in its second argument. Opposite-mode adjoints and the bracket give norm(D(-2k)u)^2 = 4ka, inner(D(-2k)u,D(-k)^2u) = 6k^2 inner(u,D(0)u), and norm(D(-k)^2u)^2 = 8k^2b + 4k^3a. The first identity gives a at least zero. Expanding the squared norm of D(-k)^2u - (3k/2)D(-2k)u gives exactly 8k^2b - 5k^3a. Nonnegativity for arbitrarily large k forces a = 0. Apply this diagonal vanishing at u, D(0)u, and u + D(0)u, using symmetry of D(0), to obtain 2 norm(D(0)u)^2 = 0. Finally the bracket with D(0) kills every nonzero-index mode.")),
                    Paragraph(Text("This is an elementary form of the classical c = 0 unitarity argument, proved directly with inner-product algebra and an Archimedean estimate. No classification theorem is used and no claim of literature novelty is made. Mathlib supplies the inner-product, linear-map, scalar algebra, and ordered-field infrastructure."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the intended Q134 application, A(j) denotes the actual reflected stress modes and S(j) the quadratic Sugawara modes of the transported full signed rank-24 currents, acting on the same invariant algebraic energy core. One must establish actual current transport on the joint carrier, pointwise finite Sugawara sums, actual local stress commutators, matching normalized central charge 24, opposite-mode adjoints, and high-positive truncation for both actions. If D(j) = A(j) - S(j) commutes there with every actual current, pointwise finite Sugawara sums imply that D(j) commutes with S(n). Expanding the difference bracket and cancelling the equal central terms then gives the precise zero-charge bracket of the theorem. Truncation and adjoints pass to D, so the theorem yields A(j) = S(j) on that core for all integer j. Positive energy on a common finite-energy core supplies the required truncation when the modes lower energy by their integer indices.")),
            Paragraph(Text("This conditional application does not establish the original collar or original external maps E and T. The specified projective lift and scalar coordinate anomaly remain independent application obligations. Equality of smooth smeared generators additionally requires that their mode sums agree on a common graph core and that their closures are the given self-adjoint stress generators. Compressed current correlators or finitely many stress matrix blocks do not supply the uncompressed covariance, domain, adjoint, or truncation hypotheses. A commuting factor of positive central charge permits a different stress action. Changing the phase of a genuine one-parameter lift can still shift its generator by a scalar even when the plane modes agree.")))));
}
