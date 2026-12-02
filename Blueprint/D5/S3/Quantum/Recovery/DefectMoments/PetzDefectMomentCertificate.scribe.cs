using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.DefectMoments;

internal sealed class PetzDefectMomentCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine trials give an attained scalar lower bound for the inverse spectral moment. The forward skew kernel bounds the inverse-moment tail.",
        H("Petz defect moment certificate"),
        Blocks(
            Paragraph(Text("The positive measure and its finite inverse moment are hypotheses. In the manuscript's normalization ν = J μ, where μ has mass one and J is the total mass of ν. The finite partial-trace extension requires the exact conditional resolvent remainder for the mixed left and right multiplication pencil on matrices right-supported on the reference state. Constructing the integrated vector spectral measure, identifying its endpoint inverse moment with entropy loss, and deriving the forward skew inequality are separate steps in that extension.")),
            Describe.Lean(
                DescribeId.Create("petz-defect-affine-variational-gap"),
                DeclarationHandle.Create(Prefix + "affine_variational_gap"),
                H("The integrated affine gap"),
                StatementSource.FromAuthor(Gap()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let ν be a finite positive measure on the real line. Write ae with subscript ν for a statement holding ν-almost everywhere. The measure lies in (0,B] almost everywhere, and the reciprocal is integrable. These conditions allow zero in the closed support.")),
                    Paragraph(Text("Expand the affine trial in the first four moments, then subtract the trial integrand from the reciprocal. The difference is the squared residual divided by the spectral variable. It is integrable by the identity and nonnegative by positivity of the variable. Its integral vanishes exactly when the affine trial interpolates the reciprocal almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("petz-defect-degree-one-certificate"),
                DeclarationHandle.Create(Prefix + "degree_one_certificate"),
                H("The attained degree-one certificate"),
                StatementSource.FromAuthor(Optimum()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The positive measure is now nonzero. The Gram determinant divided by the first moment is the integral of the squared centered variable against u dν, with center m₂/m₁. Vanishing of this integral forces a constant spectrum almost everywhere. In that case the constant trial m₀/m₁ attains the inverse moment.")),
                    Paragraph(Text("For a positive determinant, completing the square in the centered basis gives the attained affine value. Its correction vanishes only if the ordinary variance under ν is zero. Thus the affine value strictly exceeds the constant-trial value for every nonconstant spectrum.")),
                    Paragraph(Text("The attained maximum and the integrated gap give a support criterion. The continuous residual polynomial 1 − u(a + bu) vanishes throughout the closed support if it vanishes almost everywhere. Its value at zero is one, and its degree is at most two, so equality requires at most two positive support points. Conversely, interpolating the reciprocal at one or two positive support points gives equality. In particular, zero in the closed support gives strict inequality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("petz-defect-diagonal-rational-separation"),
                DeclarationHandle.Create(Prefix + "diagonal_rational_separation"),
                H("A three-scale rational separation"),
                StatementSource.FromAuthor(RationalCase()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The diagonal moment formula uses reference weights 1/1000, 131/250 and 19/40, with likelihoods 50, 0 and 2. In the displayed sum, choose denotes the binomial coefficient. The signed likelihood directions are 49, −1 and 1. The denominator comes from integrating the monomial of degree k against the weight 1 − w on the unit interval.")),
                    Paragraph(Text("The scalar calculation uses the diagonal moment formula and the squared residual formula N for the equal-marginal product example. Exact evaluation places N strictly between six times the constant-trial value and six times the affine value."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("petz-defect-cutoff-forward-skew"),
                DeclarationHandle.Create(Prefix + "cutoff_tail_le_of_forward_skew"),
                H("The cutoff tail from the forward skew kernel"),
                StatementSource.FromAuthor(Cutoff()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For the positive measure ν, assume the forward skew integral at shift δ is at most log(1 + δ). The kernel is bounded above by the reciprocal on the positive half-line, so the finite inverse moment makes it integrable. On (0,δ], the factor δ²/(u + δ)² is at least one quarter. The cutoff indicator therefore gives the logarithmic estimate by integral comparison. The scalar bound log(1 + δ) ≤ δ gives the linear estimate."))),
                DescribeRole.Theorem))));

    private static readonly Formula a = F.Id("a"), b = F.Id("b"), u = F.Id("u"),
        B = F.Id("B"), gram = F.Id("D"), ell = F.Id("L"), q = F.Id("Q"),
        delta = F.DeltaLower, nu = F.Nu, loss = F.Delta,
        zero = F.D(0), one = F.D(1), two = F.D(2), three = F.D(3), four = F.D(4);

    private static Formula Par(params Formula[] args) => F.Seq(F.Open, F.Seq(args), F.Close);
    private static Formula Fr(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula Pow(Formula x, Formula n) => new Formula.Power(x, n);
    private static Formula Sq(Formula x) => Pow(x, two);
    private static Formula Sub(Formula x, Formula n) => new Formula.Subscript(x, n);
    private static Formula Op(string name) => F.Seq(F.Operatorname, F.Grp(F.Id(name)));
    private static Formula R => F.Seq(F.Mathbb, F.Grp(F.Id("R")));
    private static Formula Ae(params Formula[] args) => F.Seq(Sub(Op("ae"), nu), Par(args));
    private static Formula Integrate(Formula integrand, Formula? domain = null) => F.Seq(
        domain is null ? F.Int : Sub(F.Int, domain), F.Sp, integrand, F.Thin,
        F.Mathrm, F.Grp(F.Id("d")), nu, Par(u));

    private static Formula Aligned(params Formula[] rows)
    {
        var parts = new System.Collections.Generic.List<Formula> { F.Begin, F.Grp(F.Id("aligned")) };
        for (int i = 0; i < rows.Length; i++)
        {
            if (i > 0) parts.Add(F.RowBreak);
            parts.Add(F.Amp);
            parts.Add(rows[i]);
        }
        parts.Add(F.End);
        parts.Add(F.Grp(F.Id("aligned")));
        return F.Disp(F.Seq(parts.ToArray()));
    }

    private static Formula MeasureBinder => F.Seq(F.Forall, F.Sp, nu, F.InMacro, F.Sp,
        F.Mathcal, F.Grp(F.Id("M")), Par(R));
    private static Formula InverseIntegrable => F.Seq(Fr(one, u), F.InMacro, F.Sp, Pow(ell, one), Par(nu));
    private static Formula Hypotheses() => F.Seq(
        Ae(zero, F.Lt, u, F.Le, F.Sp, B), F.Land, F.Sp, InverseIntegrable);
    private static Formula Gram(Formula m1, Formula m2, Formula m3) =>
        F.Seq(m1, m3, F.Minus, Sq(m2));
    private static Formula Correction(Formula m0, Formula m1, Formula m2) =>
        Fr(Sq(Par(m1, F.Minus, m0, Fr(m2, m1))), Fr(gram, m1));

    private static Formula MomentDefinitions()
    {
        Formula j = F.Id("j"), m = F.Id("m");
        return F.Seq(Sub(m, zero), F.Eq, nu, Par(R), F.Comma, F.Quad, F.Sp,
            Sub(m, j), F.Eq, Integrate(Pow(u, j)), F.Comma, F.Quad, F.Sp, j, F.Eq,
            one, F.Comma, two, F.Comma, three);
    }

    private static Formula TrialDefinition()
    {
        Formula m = F.Id("m");
        return F.Seq(q, Par(a, F.Comma, b), F.Eq,
            two, Par(Sub(m, zero), a, F.Plus, Sub(m, one), b), F.Minus,
            Par(Sub(m, one), Sq(a), F.Plus, two, Sub(m, two), a, b, F.Plus, Sub(m, three), Sq(b)),
            F.Comma, F.Quad, F.Sp, loss, F.Eq, Integrate(Fr(one, u)));
    }

    private static Formula Gap()
    {
        Formula f = Par(a, F.Plus, b, u), value = F.Seq(q, Par(a, F.Comma, b));
        return Aligned(
            F.Seq(MeasureBinder, F.Comma, F.Sp, a, F.Comma, b, F.Comma, B, F.InMacro, F.Sp, R),
            MomentDefinitions(), TrialDefinition(),
            F.Seq(Op("Finite"), Par(nu), F.Land, F.Sp, Hypotheses(), F.Rightarrow, F.Sp),
            F.Seq(value, F.Eq, Integrate(Par(two, f, F.Minus, u, Sq(f))), F.Land),
            F.Seq(loss, F.Minus, value, F.Eq, Integrate(Fr(Sq(Par(one, F.Minus, u, f)), u)), F.Land),
            F.Seq(value, F.Le, F.Sp, loss, F.Land, F.Sp,
                Par(loss, F.Eq, value, F.Iff, F.Sp, Ae(u, f, F.Eq, one))));
    }

    private static Formula Optimum()
    {
        Formula m = F.Id("m"), m0 = Sub(m, zero), m1 = Sub(m, one),
            m2 = Sub(m, two), m3 = Sub(m, three), baseline = Fr(Sq(m0), m1);
        Formula piecewise = F.Seq(F.Begin, F.Grp(F.Id("cases")),
            baseline, F.Amp, gram, F.Eq, zero, F.RowBreak,
            baseline, F.Plus, Correction(m0, m1, m2), F.Amp, gram, F.Neq, F.Sp, zero,
            F.End, F.Grp(F.Id("cases")));
        Formula maximum = Sub(F.Max, F.Seq(Par(a, F.Comma, b), F.InMacro, F.Sp, Pow(R, two)));
        return Aligned(
            F.Seq(MeasureBinder, F.Comma, F.Sp, B, F.InMacro, F.Sp, R),
            MomentDefinitions(), TrialDefinition(),
            F.Seq(gram, F.Eq, Gram(m1, m2, m3), F.Comma, F.Quad, F.Sp, ell, F.Eq, piecewise),
            F.Seq(Op("Finite"), Par(nu), F.Land, F.Sp, nu, F.Neq, F.Sp, zero,
                F.Land, F.Sp, Hypotheses(), F.Rightarrow, F.Sp),
            F.Seq(zero, F.Lt, m1, F.Land, F.Sp, zero, F.Le, F.Sp, gram, F.Land, F.Sp,
                Par(gram, F.Eq, zero, F.Iff, F.Sp, Ae(u, F.Eq, Fr(m1, m0))), F.Land),
            F.Seq(ell, F.Eq, maximum, F.Sp, q, Par(a, F.Comma, b), F.Land, F.Sp,
                ell, F.Le, F.Sp, loss, F.Land),
            F.Seq(Par(gram, F.Eq, zero, F.Rightarrow, F.Sp, ell, F.Eq, loss), F.Land, F.Sp,
                Par(zero, F.Lt, gram, F.Rightarrow, F.Sp, baseline, F.Lt, ell)));
    }

    private static Formula RationalCase()
    {
        Formula M = F.Id("M"), j = F.Id("j"), k = F.Id("k"), n = F.Id("N"), six = F.D(6);
        Formula m0 = Sub(M, zero), m1 = Sub(M, one), m2 = Sub(M, two), m3 = Sub(M, three);
        Formula l0 = Sub(ell, zero), l1 = Sub(ell, one), n0 = Fr(F.D(1, 7, 1, 6, 1), F.D(1, 5, 6, 2, 5));
        Formula cubic = Fr(F.D(2, 8, 9), F.D(3, 5, 5));
        Formula affine = Fr(F.D(9, 2, 1, 4, 1, 9, 1, 6, 6, 6), F.D(5, 4, 8, 8, 8, 3, 3, 8, 4, 5));
        Formula power = F.Seq(k, F.Plus, two), weight = Fr(F.D(1, 3, 1), F.D(2, 5, 0));
        Formula summand = Fr(F.Seq(Op("choose"), Par(j, F.Comma, k),
            Par(Fr(one, F.D(1, 0, 0, 0)), Pow(F.D(4, 9), power), F.Plus,
                weight, Pow(Par(F.Minus, one), power), F.Plus, Fr(F.D(1, 9), F.D(4, 0)))),
            F.Seq(Par(k, F.Plus, one), Par(k, F.Plus, two)));
        return Aligned(
            F.Seq(Sub(M, j), F.Eq, F.Sum, F.Underscore, F.Grp(k, F.Eq, zero),
                F.Caret, F.Grp(j), F.Sp, summand,
                F.Comma, F.Quad, F.Sp, j, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("N"))),
            F.Seq(gram, F.Eq, Gram(m1, m2, m3), F.Comma, F.Quad, F.Sp, n, F.Eq, Sq(Par(two, weight)),
                F.Comma, F.Quad, F.Sp, l0, F.Eq, Fr(Sq(m0), m1), F.Comma, F.Quad, F.Sp,
                l1, F.Eq, l0, F.Plus, Correction(m0, m1, m2)),
            F.Seq(m0, F.Eq, Fr(F.D(1, 7), F.D(1, 0)), F.Land, F.Sp,
                m1, F.Eq, Fr(F.D(2, 1, 3), F.D(1, 0)), F.Land, F.Sp,
                m2, F.Eq, Fr(F.D(3, 1, 2, 8, 3), F.D(6, 0)), F.Land, F.Sp,
                m3, F.Eq, Fr(F.D(1, 5, 6, 2, 5, 7, 1), F.D(1, 0, 0)), F.Land),
            F.Seq(zero, F.Lt, gram, F.Land, F.Sp, six, l0, F.Eq, cubic, F.Land, F.Sp,
                n, F.Eq, n0, F.Land, F.Sp, six, l1, F.Eq, affine, F.Land),
            F.Seq(six, l0, F.Lt, n, F.Lt, six, l1));
    }

    private static Formula Cutoff()
    {
        Formula shifted = Par(one, F.Plus, delta);
        Formula kernel = Fr(Sq(delta), F.Seq(u, Sq(Par(u, F.Plus, delta))));
        Formula log = F.Seq(F.Log, F.Sp, shifted);
        return Aligned(
            F.Seq(MeasureBinder, F.Comma, F.Sp, delta, F.InMacro, F.Sp, R),
            F.Seq(zero, F.Lt, delta, F.Land, F.Sp, Ae(zero, F.Lt, u), F.Land, F.Sp,
                InverseIntegrable, F.Land, F.Sp, Integrate(kernel), F.Le, F.Sp, log, F.Rightarrow, F.Sp),
            F.Seq(Integrate(Fr(one, u), F.Seq(zero, F.Lt, u, F.Le, F.Sp, delta)),
                F.Le, F.Sp, four, log, F.Le, F.Sp, four, delta));
    }
}
