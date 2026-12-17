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
                        + "roots of F. The signs C = 1 and C = −1 give the same conjugation on the sphere."))),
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
                        + "At horizon zero both powers are the unit lift."))),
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
                        + "Conversely two half-turns on nonparallel axes make the same sum vanish and force saturation."))),
                DescribeRole.Theorem),
            Paragraph(Text("Write θ = arccos a, γ = t/(1 − a²), "
                + "τₙ = γ sin²(nθ), Fₙ = 16τₙ(1 − τₙ), and m = min(γ, 1/2). "
                + "Fₙ is the maximum squared chord over all pure unit probes, and A(n) means that all these probes agree. "
                + "The horizons include zero. The rational results assume −1 < a < 1. For irrational θ/π "
                + "this bound follows because a = −1 and a = 1 give phase ratios 1 and 0, respectively.")),
            Horizon("rational_agreement_horizons", H("Rational agreement horizons"),
                RationalAgreementFormula(),
                "Write θ/π = p/q in lowest terms with q > 0. The least positive agreement horizon L is "
                + "1 if γ = 0, q if 0 < γ < 1, and q/gcd(q, 2) if γ = 1. For positive amplitude the roots "
                + "τₙ = 0 and τₙ = 1 reduce agreement to vanishing of n times the circle step 2θ "
                + "at γ < 1, or of n times 4θ at γ = 1, on the circle of circumference 2π. "
                + "These steps have orders q and q/gcd(q, 2). Thus all agreement horizons are multiples of L."),
            Horizon("rational_maximal_chord_range", H("Exact rational range"),
                RationalRangeFormula(),
                "For the same reduced p/q, the right-hand set uses Tⱼ = γ sin²(jπ/q). Coprimality makes "
                + "multiplication by p permute the residues modulo q. The orbit visits every grid phase, so "
                + "evaluating the sharp chord law on the grid gives the exact range."),
            Horizon("irrational_agreement_iff", H("Irrational agreement"),
                Disp(Seq(IrrationalPhase(), Sp, Implies, Sp, Parens(Seq(Agreement(), Sp, Iff, Sp,
                    Equals(GammaLower, D(0)), Sp, Lor, Sp, Equals(F.Id("n"), D(0)))))),
                "If θ/π is irrational, 2θ has infinite order on the circle of circumference 2π. So does 4θ. "
                + "At positive amplitude agreement requires the corresponding multiple to vanish, which forces n = 0."),
            Horizon("irrational_maximal_chord_closure", H("Closure of the irrational range"),
                Disp(Seq(IrrationalPhase(), Sp, Implies, Sp,
                    Equals(Seq(Overline, Grp(HorizonValues(false))), Interval()))),
                "For irrational θ/π the integer orbit of 2θ is dense on the phase circle. "
                + "The chord function is even, so integer and natural horizons have the same chord range. "
                + "The continuous phase weight (1 − cos z)/2 spans [0, 1]. Hence τ spans [0, γ], "
                + "and the parabola 16τ(1 − τ) has range [0, 16m(1 − m)] there. Continuity and density give the closure."),
            Horizon("irrational_maximal_chord_attainment", H("Attainment of the upper endpoint"),
                AttainmentFormula(),
                "Assume θ/π is irrational. Equality at the upper endpoint is equivalent to τₙ = m. "
                + "For γ = 0 this holds at every horizon. For 0 < γ ≤ 1/2 it requires nθ to be an odd "
                + "multiple of π/2. For γ = 1 it requires "
                + "nθ to be an odd multiple of π/4. Both contradict irrationality. In the remaining range "
                + "1/2 < γ < 1 the chord formula gives equality precisely when sin²(nθ) = 1/(2γ). "
                + "At positive amplitude, two attaining horizons have equal squared sines. This forces either their difference or their sum "
                + "times θ to be a multiple of π. Irrationality then forces the horizons to be equal."))));

    private static DocumentBlock Horizon(string declaration, Heading title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-')), DeclarationHandle.Create(Prefix + declaration),
            title, StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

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
