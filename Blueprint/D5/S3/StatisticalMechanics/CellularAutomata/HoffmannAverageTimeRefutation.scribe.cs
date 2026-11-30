using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class HoffmannAverageTimeRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/hoffmann2026parity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a seven-cell binary ring, the uniform mean first-hitting times of F and HA are 146363/5120 and 9163/320 microsteps, respectively. HA exceeds F by 49/1024 microsteps. Homogeneity is absorbing, and the exact rational transition equations determine these means through the convergent survival series.",
        H("Unequal mean classification times for F and HA"),
        Blocks(
            Node("step", "Asynchronous paired update", StepFormula(),
                "The configuration is a Boolean function on Fin n with modular indices. Each microstep independently selects a uniform site i. Write L, Z, R and Q for the bits at i-1, i, i+1 and i+2. Rule F activates when L differs from Z or R differs from Q. Rule HA activates when L differs from Z or when Z equals R and R differs from Q. An active selection simultaneously complements the two middle bits. An inactive selection leaves the configuration intact and still consumes a microstep. The flag a is false for F in Section 2 and true for HA in Section 3.4.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("survival", "First-hit survival probabilities", SurvivalFormula(),
                "The time-zero value is the indicator of nonhomogeneity. Each successor value is the average of the preceding values over all n site choices. Both homogeneous states are fixed by both rules, so the probability of being nonhomogeneous at time t equals the probability that the first hitting time exceeds t.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("classificationTime", "Uniform mean classification time", TimeFormula(),
                "The extended nonnegative sum of survival probabilities averaged over the 2^n labelled configurations is the expected first hitting time. The t=0 term counts all initially nonhomogeneous configurations, while the two initially homogeneous configurations contribute zero throughout. This is the microstep convention of Section 4.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "Exact equality for all positive odd sizes", ClaimFormula(),
                "Section 4.1 asks whether the average classification times of F and HA are exactly equal. The assertion quantifies over every nonzero odd natural number n.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "Seven-cell refutation", Disp(new Formula.Not(ExactEquality())),
                "For each rule, a rational value function h satisfies the first-step equation on every labelled state using all seven native site transitions. The equation adds the nonhomogeneity indicator to the mean of h after one selection. Both homogeneous states have value zero, and every other value is between 0 and 32. Rotation of odd-parity words and complementation of even-parity words are used for the value lookup. The three-step chance of absorption is at least 1/343 from any state. Thus survival at time 3k is at most (342/343)^k. Telescoping the first-step equation gives the survival sum because its remainder is bounded at 3k by 32 times this geometric factor and tends to zero. Averaging the resulting first-hitting-time expectations with weight 1/128 for each labelled state includes both homogeneous starts with time zero. The exact mean is 146363/5120 microsteps for F and 9163/320 for HA. Subtraction gives 49/1024 microsteps for HA minus F, refuting the universal equality at n=7.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("hoffmann-2026-f-ha-average-time"), ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("hoffmannaveragetime-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(formula),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula V(string s) => F.Id(s);
    private static Formula N => Seq(Mathbb, Grp(V("N")));
    private static Formula B => V("Bool");
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Config(Formula n) => new Formula.TypeArrow(Fin(n), B);
    private static Formula All(string s, Formula t, Formula p) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(s), t, p);
    private static Formula PositiveSize(Formula p) =>
        All("n", N, Seq(OpenBracket, Call("NeZero", V("n")), CloseBracket, Sp, p));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula At(Formula x, Formula i) => new Formula.Apply(x, [i]);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Or(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Or, y);
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Ne(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.NotEqual, y);
    private static Formula Ite(Formula c, Formula x, Formula y) => Call("ite", c, x, y);
    private static Formula SumOver(string s, Formula t, Formula p) =>
        Seq(Sum, Underscore, Grp(Seq(V(s), Colon, t)), Sp, p);
    private static Formula Lam(string s, Formula t, Formula p) =>
        Seq(Open, V(s), Colon, t, Sp, Mapsto, Sp, p, Close);

    private static Formula StepFormula()
    {
        Formula n = V("n"), a = V("a"), x = V("x"), i = V("i"), j = V("j");
        Formula l = At(x, Seq(i, Sp, Minus, Sp, D(1))), z = At(x, i);
        Formula r = At(x, Seq(i, Sp, Plus, Sp, D(1))), q = At(x, Seq(i, Sp, Plus, Sp, D(2)));
        Formula active = Or(Ne(l, z), And(Ne(r, q), Or(Equal(a, V("false")), Equal(z, r))));
        Formula rhs = Ite(active,
            Ite(Or(Equal(j, i), Equal(j, Seq(i, Sp, Plus, Sp, D(1)))), Call("not", At(x, j)), At(x, j)),
            At(x, j));
        return Disp(PositiveSize(All("a", B, All("x", Config(n), All("i", Fin(n),
            All("j", Fin(n), Equal(At(Call("step", a, x, i), j), rhs)))))));
    }

    private static Formula SurvivalFormula()
    {
        Formula n = V("n"), a = V("a"), x = V("x"), t = V("t"), i = V("i");
        Formula zero = Equal(Call("survival", a, D(0), x),
            Ite(All("i", Fin(n), Equal(At(x, i), At(x, D(0)))), D(0), D(1)));
        Formula next = Equal(Call("survival", a, Seq(t, Sp, Plus, Sp, D(1)), x),
            new Formula.Fraction(SumOver("i", Fin(n), Call("survival", a, t, Call("step", a, x, i))), n));
        return Disp(PositiveSize(All("a", B, All("x", Config(n), And(zero, All("t", N, next))))));
    }

    private static Formula TimeFormula()
    {
        Formula n = V("n"), a = V("a"), t = V("t"), x = V("x");
        Formula average = new Formula.Fraction(
            SumOver("x", Config(n), Call("realCast", Call("survival", a, t, x))),
            new Formula.Power(D(2), n));
        Formula expectation = Call("tsum", Lam("t", N, Call("ofReal", average)));
        return Disp(PositiveSize(All("a", B, Equal(Call("classificationTime", n, a), expectation))));
    }

    private static Formula ExactEquality()
    {
        Formula n = V("n");
        return PositiveSize(Imp(Call("Odd", n),
            Equal(Call("classificationTime", n, V("false")),
                Call("classificationTime", n, V("true")))));
    }

    private static Formula ClaimFormula() =>
        Disp(new Formula.Logic(V("claim"), FormulaLogicOperator.Iff, ExactEquality()));
}
