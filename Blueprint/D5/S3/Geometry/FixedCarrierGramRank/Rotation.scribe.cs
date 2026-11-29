using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FixedCarrierGramRank;

internal sealed class FixedCarrierGramRankRotationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/FixedCarrierGramRank/Rotation.";

    private static DocumentBlock Result(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How do rational rotation coordinates control integer powers and cyclic differences?",
        H("Quadratic unitaries and rational rotation coordinates"),
        Blocks(
            Paragraph(Text("For rational q let Plane(q) have basis 1, J with J² = −q. "
                + "Write an element c + sJ with rational coordinates Re = c and Im = s. "
                + "Conjugation sends J to −J, so a unitary has its conjugate as its inverse.")),
            Result("thm-fixed-carrier-plane-norm", "plane_norm", "The unitary norm",
                "For every rational q and unitary u in Plane(q), "
                + "Re(u)² + q Im(u)² = 1."),
            Result("thm-fixed-carrier-plane-re-div", "plane_re_div", "The real part of a quotient",
                "For unitaries u, v in Plane(q), Re(u / v) = Re(u) Re(v) + q Im(u) Im(v). "
                + "Division multiplies u by the conjugate of v."),
            Result("thm-fixed-carrier-plane-re-bound", "plane_re_bound", "A bound on real coordinates",
                "If q ≥ 0, every unitary u in Plane(q) satisfies |Re(u)| ≤ 1. "
                + "The term q Im(u)² is nonnegative in the norm identity."),
            Result("thm-fixed-carrier-integral-trace", "isIntegral_iff_trace_norm",
                "Integrality from the quadratic trace and norm",
                "Let A and R be commutative rings with R an A-algebra, and let J² = a + bJ "
                + "for a, b in R. An element z of this quadratic algebra is integral over A "
                + "exactly when its trace and norm are both integral over A. Conjugation fixes "
                + "the scalars from A. The sum and product of z and its conjugate descend "
                + "through the injective inclusion of R to give the trace and norm. Conversely, "
                + "z satisfies the monic polynomial X² − trace(z)X + norm(z) over the integral "
                + "closure of A in R. Transitivity gives integrality over A. "
                + "For J² = −13/16 + J/2 over ℚ, the element 1/4 + J has trace and norm 1, "
                + "while twice its real coordinate is the nonintegral rational 1/2. "
                + "Finite multiplicative order gives integrality over ℤ by a positive power "
                + "equal to one. The scalar 2 is integral over ℤ and has infinite order "
                + "in this rational quadratic algebra."),
            Paragraph(Text("For rational r set q = 1 − r² and let Aᵣ(n) = (r + J)ⁿ in Plane(q) "
                + "for integer n. The element r + J is unitary because r² + q = 1. "
                + "Write Rᵣ(n) and Iᵣ(n) for the coordinates of Aᵣ(n).")),
            Result("thm-fixed-carrier-rotation-parameter-pos", "parameter_pos",
                "The positive quadratic parameter",
                "If −1 < r < 1 then 1 − r² > 0, since it is the product (1 − r)(1 + r)."),
            Result("thm-fixed-carrier-angle-zero", "angle_zero", "The zeroth power",
                "For every rational r, Aᵣ(0) is the algebra unit 1."),
            Result("thm-fixed-carrier-angle-one", "angle_one", "The first real coordinate",
                "For every rational r, Rᵣ(1) = r."),
            Result("thm-fixed-carrier-angle-recurrence", "angle_recurrence",
                "The recurrence for integer powers",
                "For every rational r and integer n, Rᵣ(n + 2) = 2r Rᵣ(n + 1) − Rᵣ(n). "
                + "The relation (r + J)² − 2r(r + J) + 1 = 0 holds in Plane(1 − r²)."),
            Result("thm-fixed-carrier-angle-two", "angle_two", "The real coordinate at lag two",
                "For every rational r, Rᵣ(2) = 2r² − 1."),
            Result("thm-fixed-carrier-angle-neg-one", "angle_neg_one",
                "The real coordinate at lag minus one",
                "For every rational r, Rᵣ(−1) = r because conjugation preserves the real coordinate."),
            Result("thm-fixed-carrier-angle-re-sub", "angle_re_sub", "The difference of two lags",
                "For rational r and integers n, m, Rᵣ(n − m) = Rᵣ(n) Rᵣ(m) "
                + "+ (1 − r²) Iᵣ(n) Iᵣ(m). This is the quotient identity for the two powers."),
            Result("thm-fixed-carrier-admissible-trace", "two_mul_not_integral",
                "The trace of an admissible parameter",
                "Call a rational r admissible when −1 < r < 1 and r avoids −1/2, 0, and 1/2. "
                + "Then 2r is not integral over ℤ. A rational algebraic integer strictly "
                + "between −2 and 2 must be −1, 0, or 1."),
            Result("thm-fixed-carrier-angle-re-strict", "angle_re_strict",
                "Strict separation at a nonzero lag",
                "For admissible r and every nonzero integer n, |Rᵣ(n)| < 1. Here q > 0. "
                + "Equality in the norm bound would give Iᵣ(n) = 0 and Aᵣ(n) = ±1, "
                + "making (r + J)²ⁿ = 1. The trace 2r rules out finite order."),
            Paragraph(Text("In Plane(3), the element ζ = (1 + J)/2 has order six. "
                + "For k in ℤ/6ℤ write C(k) and S(k) for the two rational coordinates "
                + "of ζᵏ. In order from k = 0 through k = 5, the real coordinates are "
                + "1, 1/2, −1/2, −1, −1/2, 1/2 and the J-coordinates are "
                + "0, 1/2, 1/2, 0, −1/2, −1/2.")),
            Result("thm-fixed-carrier-cyclic-re-sub", "cyclic_re_sub",
                "The cyclic difference formula",
                "For all k, h in ℤ/6ℤ, C(k − h) = C(k) C(h) + 3 S(k) S(h). "
                + "The factor 3 comes from J² = −3."),
            Result("thm-fixed-carrier-cyclic-bound", "cyclic_bound", "The cyclic real bound",
                "For every k in ℤ/6ℤ, |C(k)| ≤ 1."),
            Result("thm-fixed-carrier-cyclic-re-one", "cyclic_re_one", "The identity coordinate",
                "For k in ℤ/6ℤ, C(k) = 1 if and only if k = 0.")),
        []));
}
