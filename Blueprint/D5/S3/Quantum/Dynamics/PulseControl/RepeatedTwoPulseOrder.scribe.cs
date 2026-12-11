using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PulseControl;

internal sealed class RepeatedTwoPulseOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.";

    private static Formula Parens(Formula x) => Seq(Open, x, Close);
    private static Formula Square(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula At(Formula x, Formula n) => Seq(x, Underscore, Grp(n));
    private static Formula Equals(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
    private static Formula And(params Formula[] clauses) => Seq(
        clauses.Select((clause, index) => index == 0 ? clause : Seq(Sp, Land, Sp, clause)).ToArray());
    private static Formula DisplayConjunction(params Formula[] clauses) => Disp(new Formula.Aligned(
        [.. clauses.Select((clause, index) => index == 0 ? clause : Seq(Land, Sp, clause))]));
    private static Formula Call(string name, Formula arg) =>
        Seq(Operatorname, Grp(F.Id(name)), Parens(arg));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Bloch-sphere comparison, recurrence, and horizon range for repeated orders of two pulses.",
        H("Chapter 11.3 · Repeated pulse orders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("repeated-two-pulse-geometry"),
                DeclarationHandle.Create(Prefix + "repeated_order_geometry"),
                H("Sharp chord and agreement of the repeated orders"),
                StatementSource.FromAuthor(GeometryFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose pure unit axes u and v, real pulse areas α and β, and a natural horizon n. "
                        + "Let A and B be the two Hamilton pulse lifts, P = BA and Q = AB. Write Pₙ = Pⁿ, Qₙ = Qⁿ, "
                        + "C = P̄ₙQₙ, w = Im C and τ = ‖Qₙ − Pₙ‖²/4. Let U be the sphere of pure unit probes. "
                        + "The function d(x) is the squared distance between QₙxQ̄ₙ and PₙxP̄ₙ. In the formula, "
                        + "F = 16τ(1 − τ), z = w/‖w‖ with totalized division, "
                        + "and E(x) means equality of the conjugated outputs.")),
                    Paragraph(Text("The auxiliary unit lift Bₙ = PₙĀ satisfies BₙA = Pₙ and ABₙ = Qₙ. "
                        + "The second identity follows by raising the intertwining relation AP = QA to the corresponding "
                        + "powers on each side of A. Polar form realizes Bₙ as one pulse, so the sharp one-round "
                        + "comparison applies. Unit-pair polarization identifies its parameter as τ. "
                        + "The attaining probe forces agreement on the entire sphere to occur precisely at the two "
                        + "roots of F. The signs C = 1 and C = −1 give the same conjugation on the sphere.")),
                    Paragraph(Text("令 P、Q 为两种单轮次序的单位四元数提升，C = P̄ₙQₙ，τ 为两幂之差的模平方的四分之一。"
                        + "构造 Bₙ = PₙĀ，由 AP = QA 得到 BₙA = Pₙ 及 ABₙ = Qₙ。用极分解将 Bₙ 写为一次脉冲，"
                        + "即可应用单轮尖锐弦长公式。单位纯探针垂直于 Im C 时达到最大值，全部探针重合当且仅当 τ 为 0 或 1。"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeated-two-pulse-phase"),
                DeclarationHandle.Create(Prefix + "repeated_order_phase"),
                H("Common scalar and noncentral phase law"),
                StatementSource.FromAuthor(PhaseFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the same lifts and pure unit axes. Write a = Re P, τ = ‖Qⁿ − Pⁿ‖²/4 "
                        + "and let t be the one-round order parameter. Abbreviate the cosine and sine of each half-angle "
                        + "by c and s with the corresponding area subscript. "
                        + "The dot product is the Euclidean one on the imaginary coordinates.")),
                    Paragraph(Text("Unit-pair polarization gives ‖Q − P‖² = 4t. "
                        + "The parallelogram identity on the imaginary parts gives "
                        + "4t + ‖Im P + Im Q‖² = 4(1 − a²), including a = ±1. "
                        + "Both unit lifts have polar angle arccos a. De Moivre's formula cancels the "
                        + "two identical scalar power terms and scales their difference by "
                        + "sin(n arccos a)/sin(arccos a) when −1 < a < 1. "
                        + "At horizon zero both powers are the unit lift.")),
                    Paragraph(Text("两个提升具有相同实部 a，虚部和与虚部差满足平行四边形恒等式，故 0 ≤ t ≤ 1 − a²。"
                        + "若 a = ±1，则 P = Q，任意轮数的输出相同。若 −1 < a < 1，则两幂的实部相消，"
                        + "虚部之差按 sin(nθ)/sin θ 缩放，其中 θ = arccos a。"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeated-two-pulse-half-turn-amplitude"),
                DeclarationHandle.Create(Prefix + "phase_amplitude_eq_one_iff"),
                H("When the phase amplitude reaches one"),
                StatementSource.FromAuthor(AmplitudeFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the noncentral scalar hypothesis −1 < a < 1, the phase amplitude is "
                        + "γ = t/(1 − a²). Saturation forces the sum of the imaginary parts of P and Q to vanish. "
                        + "That sum is twice (cᵦsₐu + cₐsᵦv). At saturation t is positive, so both sine factors "
                        + "are nonzero and the squared axis dot product is strictly less than one. "
                        + "The latter gives independent axes, so both cosine factors vanish. "
                        + "Conversely two half-turns on nonparallel axes make the same sum vanish and force saturation.")),
                    Paragraph(Text("在 −1 < a < 1 时，γ = t/(1 − a²)。若 γ = 1，两虚部之和为零，且 t > 0。"
                        + "两个正弦因子均非零，转轴线性无关，故两个半角余弦均为零。反过来，绕不平行轴的两次半转"
                        + "使虚部和为零，从而 γ = 1。"))),
                DescribeRole.Theorem),
            Paragraph(Text("Write θ = arccos a, γ = t/(1 − a²), "
                + "τₙ = γ sin²(nθ), Fₙ = 16τₙ(1 − τₙ), and m = min(γ, 1/2). "
                + "Fₙ is the maximum squared chord over all pure unit probes, and A(n) means that all these probes agree. "
                + "The horizons include zero. The rational results assume −1 < a < 1. For irrational θ/π "
                + "this bound follows because a = −1 and a = 1 give phase ratios 1 and 0, respectively.")),
            Paragraph(Text("记 θ = arccos a、γ = t/(1 − a²)、τₙ = γ sin²(nθ)、"
                + "Fₙ = 16τₙ(1 − τₙ)、m = min(γ, 1/2)。Fₙ 是单位纯探针上的最大弦长平方，A(n) 表示"
                + "所有这些探针在第 n 轮后重合。轮数从零开始。有理相位的结论假设 −1 < a < 1。"
                + "若 θ/π 无理，此界自动成立，因为 a = −1 与 a = 1 分别给出相位比值 1 与 0。")),
            Horizon("rational_agreement_horizons", H("Rational agreement horizons · 有理相位的重合轮数"),
                RationalAgreementFormula(),
                "Write θ/π = p/q in lowest terms with q > 0. The least positive agreement horizon L is "
                + "1 if γ = 0, q if 0 < γ < 1, and q/gcd(q, 2) if γ = 1. For positive amplitude the roots "
                + "τₙ = 0 and τₙ = 1 reduce agreement to vanishing of n times the circle step 2θ "
                + "at γ < 1, or of n times 4θ at γ = 1, on the circle of circumference 2π. "
                + "These steps have orders q and q/gcd(q, 2). Thus all agreement horizons are multiples of L.",
                "设 θ/π = p/q 为最简分数，q > 0。首次正轮数重合出现在第 L 轮。γ = 0 时 L = 1，"
                + "0 < γ < 1 时 L = q，γ = 1 时 L = q/gcd(q, 2)。当 γ > 0，τₙ = 0 或 1 的条件"
                + "等价于在周长为 2π 的圆上，2θ 的 n 倍在 γ < 1 时为零，或 4θ 的 n 倍在 γ = 1 时为零。"
                + "两步长的阶分别为 q 与 q/gcd(q, 2)，所以全部重合轮数恰为 L 的倍数。"),
            Horizon("rational_maximal_chord_range", H("Exact rational range · 有理相位的精确值域"),
                RationalRangeFormula(),
                "For the same reduced p/q, the right-hand set uses Tⱼ = γ sin²(jπ/q). Coprimality makes "
                + "multiplication by p permute the residues modulo q. The orbit visits every grid phase, so "
                + "evaluating the sharp chord law on the grid gives the exact range.",
                "沿用最简分数 p/q，右边集合中的 Tⱼ = γ sin²(jπ/q)。由于 p 与 q 互素，乘以 p 置换模 q 的剩余类。"
                + "轨道经过网格的每个相位，将网格相位代入尖锐弦长公式即可得到精确值域。"),
            Horizon("irrational_agreement_iff", H("Irrational agreement · 无理相位的重合"),
                Disp(Seq(IrrationalPhase(), Sp, Implies, Sp, Parens(Seq(Agreement(), Sp, Iff, Sp,
                    Equals(GammaLower, D(0)), Sp, Lor, Sp, Equals(F.Id("n"), D(0)))))),
                "If θ/π is irrational, 2θ has infinite order on the circle of circumference 2π. So does 4θ. "
                + "At positive amplitude agreement requires the corresponding multiple to vanish, which forces n = 0.",
                "若 θ/π 无理，则 2θ 与 4θ 在周长为 2π 的圆上均有无限阶。当 γ > 0 时，"
                + "重合意味着相应步长的 n 倍为零，因此 n = 0。"),
            Horizon("irrational_maximal_chord_closure", H("Closure of the irrational range · 无理相位值域的闭包"),
                Disp(Seq(IrrationalPhase(), Sp, Implies, Sp,
                    Equals(Seq(Overline, Grp(HorizonValues(false))), Interval()))),
                "For irrational θ/π the integer orbit of 2θ is dense on the phase circle. "
                + "The chord function is even, so integer and natural horizons have the same chord range. "
                + "The continuous phase weight (1 − cos z)/2 spans [0, 1]. Hence τ spans [0, γ], "
                + "and the parabola 16τ(1 − τ) has range [0, 16m(1 − m)] there. Continuity and density give the closure.",
                "若 θ/π 无理，步长 2θ 的整数轨道在相位圆上稠密。弦长函数为偶函数，所以整数轮数"
                + "与自然数轮数给出同一值域。连续相位权重 (1 − cos z)/2 取遍 [0, 1]，故 τ 取遍 [0, γ]。"
                + "抛物线 16τ(1 − τ) 在此区间的值域为 [0, 16m(1 − m)]，由连续性和稠密性得到闭包。"),
            Horizon("irrational_maximal_chord_attainment", H("Attainment of the upper endpoint · 上端点的达到条件"),
                AttainmentFormula(),
                "Assume θ/π is irrational. Equality at the upper endpoint is equivalent to τₙ = m. "
                + "For γ = 0 this holds at every horizon. For 0 < γ ≤ 1/2 it requires nθ to be an odd "
                + "multiple of π/2. For γ = 1 it requires "
                + "nθ to be an odd multiple of π/4. Both contradict irrationality. In the remaining range "
                + "1/2 < γ < 1 the chord formula gives equality precisely when sin²(nθ) = 1/(2γ). "
                + "At positive amplitude, two attaining horizons have equal squared sines. This forces either their difference or their sum "
                + "times θ to be a multiple of π. Irrationality then forces the horizons to be equal.",
                "假设 θ/π 无理。达到上端点等价于 τₙ = m。γ = 0 时每一轮都达到上端点。"
                + "0 < γ ≤ 1/2 时，nθ 必须是 π/2 的奇数倍。"
                + "γ = 1 时，nθ 必须是 π/4 的奇数倍。两者均与无理性矛盾。当 1/2 < γ < 1 时，"
                + "弦长公式给出取等的充要条件 sin²(nθ) = 1/(2γ)。振幅为正时，若两个轮数均达到上端点，"
                + "则对应的正弦平方相等，"
                + "它们的差或和乘 θ 必为 π 的整数倍，由无理性可知两个轮数相同。"))));

    private static DocumentBlock Horizon(string declaration, Heading title, Formula formula, string en, string zh) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-')), DeclarationHandle.Create(Prefix + declaration),
            title, StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(en)), Paragraph(Text(zh))), DescribeRole.Theorem);

    private static Formula Agreement() => Call("A", F.Id("n"));

    private static Formula IrrationalPhase() => Call("Irrational", Seq(Frac, Grp(Theta), Grp(Pi)));

    private static Formula RationalAgreementFormula()
    {
        var n = F.Id("n");
        var l = F.Id("L");
        return DisplayConjunction(
            Parens(Seq(Forall, Sp, n, Comma, Sp, Parens(Seq(Agreement(), Sp, Iff, Sp, l, Sp, Mid, Sp, n)))),
            Equals(l, Seq(Min, Braces(Seq(n, Sp, Mid, Sp, D(0), Lt, n, Sp, Land, Sp, Agreement())))));
    }

    private static Formula Braces(Formula content) =>
        Seq(OpenBrace, content, CloseBrace);

    private static Formula HorizonValues(bool grid)
    {
        var n = F.Id("n");
        var j = F.Id("j");
        var t = At(F.Id("T"), j);
        return grid
            ? Braces(Seq(D(1, 6), t, Parens(Seq(D(1), Minus, t)), Sp, Mid, Sp, D(0), Sp, Leq, Sp, j, Sp, Lt, Sp, F.Id("q")))
            : Braces(Seq(At(F.Id("F"), n), Sp, Mid, Sp, n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N"))));
    }

    private static Formula RationalRangeFormula() => Disp(Equals(HorizonValues(false), HorizonValues(true)));

    private static Formula Upper() => Seq(D(1, 6), F.Id("m"), Parens(Seq(D(1), Minus, F.Id("m"))));

    private static Formula Interval() => Seq(OpenBracket, D(0), Comma, Sp, Upper(),
        CloseBracket);

    private static Formula AttainmentFormula()
    {
        var n = F.Id("n");
        var horizon = Seq(n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")));
        var reachesUpper = Equals(At(F.Id("F"), n), Upper());
        var attainment = Braces(Seq(horizon, Sp, Mid, Sp, reachesUpper));
        var middle = And(Seq(Frac, Grp(D(1)), Grp(D(2)), Sp, Lt, Sp, GammaLower, Sp, Lt, Sp, D(1)),
            Equals(Seq(Square(Sin), Parens(Seq(n, Theta))), Seq(Frac, Grp(D(1)), Grp(Seq(D(2), GammaLower)))));
        var criterion = Parens(Seq(Forall, Sp, horizon, Comma, Sp, Parens(Seq(reachesUpper,
            Sp, Iff, Sp, Equals(GammaLower, D(0)), Sp, Lor, Sp, Parens(middle)))));
        var unique = Parens(Seq(D(0), Sp, Lt, Sp, GammaLower, Sp, Implies, Sp,
            Vert, attainment, Vert, Sp, Leq, Sp, D(1)));
        return Disp(Seq(IrrationalPhase(), Sp, Implies, Sp,
            Parens(new Formula.Aligned([criterion, Seq(Land, Sp, unique)]))));
    }

    private static Formula GeometryFormula()
    {
        var c = F.Id("C");
        var w = F.Id("w");
        var x = F.Id("x");
        var f = F.Id("F");
        var d = Seq(F.Id("d"), Parens(x));
        var unit = Seq(x, Sp, InMacro, Sp, F.Id("U"));
        var dot = Seq(w, Sp, Cdot, Sp, x);
        var radius = Square(Seq(Vert, Sp, w, Sp, Vert));
        var oneMinus = Parens(Seq(D(1), Minus, Tau));
        var all = Seq(Forall, Sp, unit, Comma, Sp);
        var agreement = Seq(F.Id("E"), Parens(x));
        var poles = Seq(w, Sp, Eq, Sp, D(0), Sp, Lor, Sp, x, Sp, Eq, Sp, F.Id("z"),
            Sp, Lor, Sp, x, Sp, Eq, Sp, Minus, F.Id("z"));
        return DisplayConjunction(
            Seq(D(0), Sp, Leq, Sp, Tau, Sp, Leq, Sp, D(1)),
            Equals(Seq(Re, Sp, c), Seq(D(1), Minus, D(2), Tau)),
            Equals(radius, Seq(D(4), Tau, oneMinus)),
            Parens(Seq(c, Sp, Eq, Sp, D(1), Sp, Iff, Sp, Tau, Sp, Eq, Sp, D(0))),
            Parens(Seq(c, Sp, Eq, Sp, Minus, D(1), Sp, Iff, Sp, Tau, Sp, Eq, Sp, D(1))),
            Parens(Seq(Exists, Sp, unit, Comma, Sp, Equals(d, f))),
            Parens(Seq(all, And(
                Equals(d, Seq(D(4), Parens(Seq(radius, Minus, Square(Parens(dot)))))),
                Seq(d, Sp, Leq, Sp, f),
                Parens(Seq(Equals(d, f), Sp, Iff, Sp, Equals(dot, D(0)))),
                Parens(Seq(Equals(d, D(0)), Sp, Iff, Sp, poles))))),
            Parens(Seq(Parens(Seq(all, agreement)), Sp, Iff, Sp,
                Equals(Tau, D(0)), Sp, Lor, Sp, Equals(Tau, D(1)))));
    }

    private static Formula PhaseFormula()
    {
        var a = F.Id("a");
        var t = F.Id("t");
        var p = F.Id("P");
        var q = F.Id("Q");
        var denominator = Seq(D(1), Minus, Square(a));
        var interior = Seq(Minus, D(1), Sp, Lt, Sp, a, Sp, Lt, Sp, D(1));
        var cProduct = Seq(At(F.Id("c"), Alpha), At(F.Id("c"), Beta));
        var sProduct = Seq(At(F.Id("s"), Alpha), At(F.Id("s"), Beta));
        var dot = Parens(Seq(F.Id("u"), Sp, Cdot, Sp, F.Id("v")));
        var phase = Seq(F.Id("n"), Sp, Call("arccos", a));
        return DisplayConjunction(
            Equals(Seq(Re, Sp, q), a),
            Equals(a, Seq(cProduct, Minus, sProduct, dot)),
            Seq(Minus, D(1), Sp, Leq, Sp, a, Sp, Leq, Sp, D(1)),
            Seq(D(0), Sp, Leq, Sp, t, Sp, Leq, Sp, denominator),
            Parens(Seq(Parens(Seq(Equals(a, Seq(Minus, D(1))), Sp, Lor, Sp, Equals(a, D(1)))),
                Sp, Implies, Sp, And(Equals(p, q), Equals(Tau, D(0))))),
            Parens(Seq(interior, Sp, Implies, Sp,
                Equals(Tau, Seq(Frac, Grp(t), Grp(denominator), Sp, Square(Sin), Parens(phase))))));
    }

    private static Formula AmplitudeFormula()
    {
        var a = F.Id("a");
        var dot = Parens(Seq(F.Id("u"), Sp, Cdot, Sp, F.Id("v")));
        return Disp(Seq(Minus, D(1), Sp, Lt, Sp, a, Sp, Lt, Sp, D(1), Sp, Implies, Sp,
            Parens(Seq(Equals(GammaLower, D(1)), Sp, Iff, Sp, And(
                Equals(Call("cos", Seq(Frac, Grp(Alpha), Grp(D(2)))), D(0)),
                Equals(Call("cos", Seq(Frac, Grp(Beta), Grp(D(2)))), D(0)),
                Seq(Square(dot), Sp, Lt, Sp, D(1)))))));
    }
}
