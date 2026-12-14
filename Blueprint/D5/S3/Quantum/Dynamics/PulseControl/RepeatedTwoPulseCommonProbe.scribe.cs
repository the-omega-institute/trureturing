using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PulseControl;

internal sealed class RepeatedTwoPulseCommonProbeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.";

    private static Formula At(string symbol, Formula index) => Seq(F.Id(symbol), Underscore, Grp(index));
    private static Formula App(string symbol, Formula arg) => Seq(F.Id(symbol), Open, arg, Close);
    private static Formula Condition(Formula left, Formula right) => Seq(left, Sp, Iff, Sp, right);
    private static Formula PureSphere => Seq(Mathbb, Grp(F.Id("S")), Caret, Grp(D(2)));
    private static Formula Optimal(Formula index) => App("O", Seq(index, Comma, Sp, F.Id("x")));
    private static Formula PurePower(Formula index) =>
        Seq(Operatorname, Grp(F.Id("Im")), Open, F.Id("P"), Caret, Grp(index), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common optimal pure probes for repeated orders of two pulses.",
        H("Common optimal probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-horizons-certify-common-optimality"),
                DeclarationHandle.Create(Prefix + "common_probe_iff"),
                H("Horizons one and two certify every horizon"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("n"), Comma, Sp, Optimal(F.Id("n")), Close, Sp, Iff, Sp,
                    Open, Optimal(D(1)), Sp, Land, Sp, Optimal(D(2)), Close, Sp, Iff, Sp,
                    Open, Open, F.Id("a"), F.Id("d"), Close, Sp, Cdot, Sp, F.Id("x"), Eq, D(0), Sp, Land, Sp,
                    F.Id("h"), Sp, Cdot, Sp, F.Id("x"), Eq, D(0), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let the pulse products be P = BA and Q = AB, with common real part a "
                    + "and imaginary parts p and q. For a pure unit probe x, O(n, x) means optimality at n. Set d = q − p and h = Im(pq). "
                    + "The shared scalar recurrence starts at (1, 0) and sends (c, s) to "
                    + "(ac − (1 − a²)s, c + as). The existing sharp-chord criterion applies "
                    + "to the normal wₙ = cₙsₙd − sₙ²h. The identities w₁ = ad − h "
                    + "and w₂ − 4a²w₁ = −2ad recover both constraints. "
                    + "When a vanishes the recurrence gives cₙsₙ = 0 for every horizon."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-optimal-probe-classification"),
                DeclarationHandle.Create(Prefix + "common_probe_classification"),
                H("Sphere, great circle, or opposite pair"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("C"), Sp, Neq, Sp, Emptyset, Comma, Sp,
                    F.Id("C"), Sp, InMacro, Sp, OpenBrace, PureSphere, Comma, Sp,
                    App("G", At("w", D(1))), Comma, Sp,
                    OpenBrace, F.Id("z"), Comma, Sp, Minus, F.Id("z"), CloseBrace, CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write C for the common equality set, G(w₁) for the great circle perpendicular to w₁, "
                    + "and z for the normalized p + q when nonzero. Equal imaginary norms give d "
                    + "perpendicular to p + q. When both a and h are nonzero, "
                    + "the vector triple product makes the cross product of h and d a nonzero "
                    + "multiple of p + q, yielding its two normalized directions. If p = q, or if a = 0 "
                    + "and p = −q, the entire sphere qualifies. The remaining case, with a = 0 or h = 0, has "
                    + "a nonzero first normal and its perpendicular great circle. Each case "
                    + "has attaining probes and requires zero, one, or two tests respectively."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chosen-pair-certifies-common-optimality"),
                DeclarationHandle.Create(Prefix + "pair_certifies_iff"),
                H("Which chosen horizon pairs certify optimality"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(F.Id("m"), Sp, Leq, Sp, F.Id("n"), Comma, Quad, Sp,
                        F.Id("a"), Sp, Neq, Sp, D(0), Comma, Quad, Sp, F.Id("h"), Sp, Neq, Sp, D(0)),
                    Condition(
                        App("Cert", Seq(F.Id("m"), Comma, Sp, F.Id("n"))),
                        Seq(PurePower(F.Id("m")), Sp, Neq, Sp, D(0), Sp, Land, Sp,
                            PurePower(F.Id("n")), Sp, Neq, Sp, D(0), Sp, Land, Sp,
                            PurePower(Seq(F.Id("n"), Minus, F.Id("m"))), Sp, Neq, Sp, D(0)))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural horizons, Cert(m, n) means these tests imply all-horizon optimality for any pure unit probe. In the rank-two case, order the normal coefficients "
                    + "by the columns d and h. The determinant is −sₘsₙsₙ₋ₘ. "
                    + "A nonzero determinant recovers both orthogonality constraints. If it "
                    + "vanishes, one of the two tests implies the other and single-horizon "
                    + "minimality gives a counterexample to certification. The three factors "
                    + "are nonzero precisely when the corresponding powers of P have "
                    + "nonzero imaginary parts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-horizon-pair-probes"),
                DeclarationHandle.Create(Prefix + "singular_pair_probes"),
                H("Equality sets when two horizon tests are dependent"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(F.Id("m"), Sp, Leq, Sp, F.Id("n"), Comma, Quad, Sp,
                        F.Id("h"), Sp, Neq, Sp, D(0)),
                    Seq(Forall, Sp, F.Id("k"), Comma, Sp, Condition(
                        Seq(At("w", F.Id("k")), Sp, Eq, Sp, D(0)),
                        Seq(PurePower(F.Id("k")), Sp, Eq, Sp, D(0)))),
                    Seq(PurePower(F.Id("m")), Sp, Eq, Sp, D(0), Sp, Land, Sp,
                        PurePower(F.Id("n")), Sp, Eq, Sp, D(0), Quad, Sp, Implies, Sp, Quad, Sp,
                        F.Id("C"), Sp, Eq, Sp, PureSphere),
                    Seq(PurePower(F.Id("n")), Sp, Eq, Sp, D(0), Quad, Sp, Implies, Sp, Quad, Sp,
                        F.Id("C"), Sp, Eq, Sp, App("G", At("w", F.Id("m")))),
                    Seq(PurePower(F.Id("m")), Sp, Eq, Sp, D(0), Quad, Sp, Implies, Sp, Quad, Sp,
                        F.Id("C"), Sp, Eq, Sp, App("G", At("w", F.Id("n")))),
                    Seq(PurePower(Seq(F.Id("n"), Minus, F.Id("m"))), Sp, Eq, Sp, D(0),
                        Quad, Sp, Implies, Sp, Quad, Sp, At("w", F.Id("n")), Sp, Eq, Sp,
                        At("w", F.Id("m")), Comma, Quad, Sp, F.Id("C"), Sp, Eq, Sp,
                        App("G", At("w", F.Id("m"))))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here h = Im(pq), C is the set of pure unit probes optimal at m and n, and G(w) consists "
                    + "of all pure unit vectors perpendicular to w. For a nonzero normal this is a great circle. "
                    + "The cross component of the normal has the negative square of the imaginary coefficient. "
                    + "It detects inactivity because p × q is nonzero and perpendicular to q − p. "
                    + "This nonparallel condition is needed. Opposite imaginary directions can give a scalar "
                    + "relative lift even when the individual powers still have imaginary parts. "
                    + "When the separation power is real, the coefficient addition law multiplies both "
                    + "coefficients by the same sign. The natural subtraction n − m denotes this separation because m ≤ n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-universal-pair-of-horizons"),
                DeclarationHandle.Create(Prefix + "universally_certifying_pair_iff"),
                H("Only horizons one and two certify every pulse pair"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(F.Id("m"), Sp, Lt, Sp, F.Id("n")),
                    Condition(
                        App("Universal", Seq(F.Id("m"), Comma, Sp, F.Id("n"))),
                        Seq(F.Id("m"), Sp, Eq, Sp, D(1), Sp, Land, Sp, F.Id("n"), Sp, Eq, Sp, D(2)))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Universal(m, n) means certification for all choices of pulses, with m < n. For a candidate with largest horizon N ≥ 3, set a = cos(π/N). "
                    + "Choose two orthogonal pure unit axes and the same half-angle for both "
                    + "pulses, with cosine √a and sine √(1 − a). The products have scalar "
                    + "part a and a nonzero cross product of their imaginary parts. The "
                    + "imaginary part of the Nth power vanishes, so the chosen pair fails "
                    + "the determinant criterion. A pair containing zero fails the same "
                    + "criterion on any rank-two instance."))),
                DescribeRole.Theorem))));
}
