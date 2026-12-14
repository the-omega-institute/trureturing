using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class WorldlineProperTimeMinimalLegsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-leg proper-time threshold determines the minimum number of positive-duration causal legs.",
        H("Minimum leg count at prescribed velocity moments"),
        Blocks(
            Paragraph(Text("Fix an inertial frame with light speed one and total coordinate duration T > 0. A path realizes (m, s, h) if its causal velocities have weighted mean m and weighted square speed s, and its proper time is Th. The normalized duration of every leg is strictly positive. Causality permits unit speeds, which contribute zero proper time.")),
            Paragraph(Text("Write a = ||m||, V = s - a², and U = sqrt(1 - s). In a nonzero real inner product space the admissible data have a² ≤ s ≤ 1 and L ≤ h ≤ U. The endpoint L is the lower function in WorldlineProperTimeMoments.properTime_moments. The formulas use Realizes for the stated path conditions and Along(e, p) when each velocity in p is a signed multiple of e. The function twoLegLower is H below.")),
            Theorem("one-leg", "one_leg_iff", "One leg and zero variance", OneLeg(),
                "One leg is possible exactly when s = a² ≤ 1 and h = U. Its weight is one and its velocity is m. In any realizing path with s = a², each velocity equals m. The weighted sum of ||v - m||² is s - a², so strict positivity of the durations forces every summand to vanish. This statement also holds in the zero spatial space."),
            Theorem("two-leg-range", "two_leg_range", "Exact two-leg interval", TwoLegs(),
                "For V > 0 put H = (1 - a) sqrt((1 - s)/(1 - 2a + s)). Exactly two legs are possible if and only if s ≤ 1 and H ≤ h ≤ U. Given any two-leg realization, a collinear pair also exists along a unit direction e with m = a e.",
                "For s < a the established lower endpoint is H. For a ≤ s, sort the speed magnitudes as u ≤ v and put weight p on v. The reverse triangle inequality gives pv - (1 - p)u ≤ a. The second moment is uv + (v - u)(pv - (1 - p)u) ≤ a + (1 - a)u. Hence both speeds are at least r = (s - a)/(1 - a). Each clock factor f satisfies f² ≤ f sqrt(1 - r²). Averaging gives the bound H for s < 1. At s = 1 the two-leg interval is the singleton {0}.",
                "For sufficiency choose e along m, or any unit e if m = 0. Vary b over [sqrt(s) - a, 1 - a]. The signed speeds along e are a + b and a - V/b, with weights V/(V + b²) and b²/(V + b²). Both speeds increase with b and their endpoints are (sqrt(s), -sqrt(s)) and (1, (a - s)/(1 - a)). The weights stay positive and the moments are fixed. The continuous clock joins U to H. At s = 1 the parameter interval collapses and the signed speeds are ±1 with weights (1 ± a)/2."),
            Theorem("three-legs-below", "three_legs_below", "Exact minimum of three legs and an explicit realization", ThreeLegs(),
                "The clock gap s ≤ 1 and L ≤ h < H is equivalent to minimum length three. MinimumThree requires a three-leg realization and requires each realizing list to have length at least three. Normalized duration excludes the empty list. The gap forces a < s < 1 and a² < s. Any zero-variance realization gives a singleton with the same clock, so minimum three forces positive variance. For positive variance the two-leg theorem supplies a pair whenever h ≥ H.",
                "The clock gap is also equivalent to the existence of the displayed signed-speed realization. Take signed speeds -t, +1, -1 with 0 ≤ t < r = (s - a)/(1 - a) along a unit e with m = a e. The weights in that order are w = (1 - s)/(1 - t²), (1 - w + (a + wt))/2 and (1 - w - (a + wt))/2. The negative-null weight is strictly positive because w(1 + t) < 1 - a. The positive-null weight is at least as large, and w > 0.",
                "For these data the normalized clock (1 - s)/sqrt(1 - t²) increases from 1 - s at t = 0 to H at t = r. The weight of the negative-null leg vanishes at t = r, where the two-leg theorem supplies a pair. For s ≤ a in the feasible moment class the lower endpoint equals H, including the rest-and-null boundary s = a. At s = 1 the endpoints coincide at zero.",
                "The nonzero-space assumption is needed to construct an axis. At m = 0, s = 1/2 and h = 1/2 the scalar clock gap holds. In the zero space every velocity has squared norm zero."),
            Paragraph(Text("For admissible data the minimum is one when V = 0, two when V > 0 and h ≥ H, and three when V > 0 and h < H. Collinear paths suffice throughout. Three distinct velocities can also realize data with a smaller minimum. Equal durations at 0 and ±sqrt(3)/2 give a = 0, s = 1/2 and h = 2/3, above H = 1/sqrt(3).")),
            Paragraph(Text("In Quantum Geometry §17.4 the velocities ±3/5 give a = 0 and s = 9/25. Here L = 16/25, H = sqrt((16/25)/(34/25)) = 4/sqrt(34), and U = 4/5. For T = 10 the two-leg proper times run from 40/sqrt(34) to 8. The lower proper time 32/5 requires three legs and is realized by rest and opposite null legs with durations 32/5, 9/5 and 9/5.")),
            Paragraph(Text("The exact threshold and the signed-speed constructions are the accepted result of trureturing issue #44272, comment 7703863517. The causal length model and the unconditional moment interval are inherited from WorldlineProperTimeMoments."))),
        []));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(F.Disp(Scope(formula, name != "one_leg_iff"))), AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Analysis/omegainstitute2026propersegments")),
            Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()),
            DescribeRole.Theorem);

    private static Formula OneLeg() => And(
        Group(Rel(Path(F.D(1)), F.Leftrightarrow,
            And(Rel(S, F.Eq, Square(A)), Rel(S, F.Le, F.D(1)), Rel(HClock, F.Eq, U)))),
        Group(Rel(Rel(S, F.Eq, Square(A)), F.Rightarrow,
            Quant(F.Forall, P, Rel(Realizes(P), F.Rightarrow,
                Quant(F.Forall, F.Seq(V("z"), F.Sp, F.InMacro, F.Sp, P),
                    Rel(F.Seq(V("z"), F.Dot, F.D(2)), F.Eq, M)))))));

    private static Formula TwoLegs() => Rel(Rel(Square(A), F.Lt, S), F.Rightarrow, Group(And(
        Group(Rel(Path(F.D(2)), F.Leftrightarrow,
            And(Rel(S, F.Le, F.D(1)), Rel(Threshold, F.Le, HClock), Rel(HClock, F.Le, U)))),
        Group(Rel(Path(F.D(2)), F.Rightarrow, Axis(
            Quant(F.Exists, P, And(Length(F.D(2)), Realizes(P), Op("Along", E, P)))))))));

    private static Formula ThreeLegs()
    {
        Formula t = V("t"), w = V("w");
        Formula slow = Tuple(w, Rel(F.Seq(F.Minus, t), F.Cdot, E));
        Formula plus = Tuple(new Formula.Fraction(F.Seq(F.D(1), F.Minus, w, F.Plus,
            Group(F.Seq(A, F.Plus, w, t))), F.D(2)), E);
        Formula minus = Tuple(new Formula.Fraction(F.Seq(F.D(1), F.Minus, w, F.Minus,
            Group(F.Seq(A, F.Plus, w, t))), F.D(2)), F.Seq(F.Minus, E));
        Formula pair = F.Seq(F.OpenBracket, slow, F.Comma, plus, F.Comma, minus, F.CloseBracket);
        Formula r = new Formula.Fraction(F.Seq(S, F.Minus, A), F.Seq(F.D(1), F.Minus, A));
        Formula weight = new Formula.Fraction(F.Seq(F.D(1), F.Minus, S),
            F.Seq(F.D(1), F.Minus, Square(t)));
        Formula gap = V("G");
        Formula criterion = And(Rel(S, F.Le, F.D(1)), Rel(Op("lower", A, S), F.Le, HClock),
            Rel(HClock, F.Lt, Threshold));
        Formula witness = Axis(Quant(F.Exists, t, And(Rel(F.D(0), F.Le, t), Rel(t, F.Lt, r),
            F.Seq(F.Mathrm, F.Grp(V("let")), F.Thin, Rel(w, F.Eq, weight), F.Comma,
                F.Thin, Realizes(pair)))));
        return F.Seq(F.Mathrm, F.Grp(V("let")), F.Thin, Rel(gap, F.Eq, criterion), F.Comma,
            F.Thin, And(Group(Rel(gap, F.Leftrightarrow, Op("MinimumThree", M, S, HClock))),
                Group(Rel(gap, F.Leftrightarrow, witness)),
                Group(Rel(gap, F.Rightarrow, And(Rel(A, F.Lt, S), Rel(S, F.Lt, F.D(1)))))));
    }

    private static Formula Scope(Formula formula, bool nontrivial)
    {
        Formula space = V("E"), reals = F.Seq(F.Mathbb, F.Grp(V("R")));
        Formula classes = F.Seq(Instance("NormedAddCommGroup", space),
            Instance("InnerProductSpace", reals, space));
        if (nontrivial)
            classes = F.Seq(classes, Instance("Nontrivial", space));
        return Quant(F.Forall, F.Seq(Group(Rel(space, F.Colon, V("Type"))), classes,
            Group(Rel(M, F.Colon, space)), Group(Rel(F.Seq(S, F.Comma, HClock), F.Colon, reals))),
            formula);
    }

    private static Formula Instance(string name, params Formula[] args) =>
        F.Seq(F.OpenBracket, Op(name, args), F.CloseBracket);

    private static Formula M => V("m");
    private static Formula S => V("s");
    private static Formula HClock => V("h");
    private static Formula P => V("p");
    private static Formula E => V("e");
    private static Formula A => new Formula.Norm(M);
    private static Formula U => F.Seq(F.Sqrt, F.Grp(F.D(1), F.Minus, S));
    private static Formula Threshold => Op("twoLegLower", A, S);
    private static Formula V(string name) => F.Id(name);
    private static Formula Square(Formula value) => new Formula.Power(value, F.D(2));
    private static Formula Group(Formula value) => F.Seq(F.Open, value, F.Close);
    private static Formula Tuple(params Formula[] values) => Group(Join(F.Comma, values));
    private static Formula Op(string name, params Formula[] args) =>
        F.Seq(F.Operatorname, F.Grp(V(name)), Tuple(args));
    private static Formula Rel(Formula left, Formula op, Formula right) =>
        F.Seq(left, F.Sp, op, F.Sp, right);
    private static Formula Join(Formula op, Formula[] values) =>
        values.Aggregate((left, right) => Rel(left, op, right));
    private static Formula And(params Formula[] values) => Join(F.Land, values);
    private static Formula Quant(Formula quantifier, Formula binder, Formula body) =>
        F.Seq(quantifier, F.Sp, binder, F.Comma, F.Sp, body);
    private static Formula Length(Formula n) => Rel(Op("length", P), F.Eq, n);
    private static Formula Realizes(Formula path) => Op("Realizes", M, S, HClock, path);
    private static Formula Path(Formula n) => Group(Quant(F.Exists, P, And(Length(n), Realizes(P))));
    private static Formula Axis(Formula rest) => Quant(F.Exists, E,
        And(Rel(new Formula.Norm(E), F.Eq, F.D(1)), Rel(Rel(A, F.Cdot, E), F.Eq, M), rest));
}
