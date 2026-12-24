using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.CompactGroups;

internal sealed class CapCentreDivergenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.";
    private static readonly LibraryNoteRef PinskyTaylor =
        LibraryNoteRef.Create("D5/L/Fourier/pinskytaylor1997pointwise");
    private static readonly LibraryNoteRef Taylor =
        LibraryNoteRef.Create("D5/L/Fourier/taylor2001pointwise");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The partial sums of the character expansion of a cap of the three-sphere oscillate for ever at the centre of the cap.",
        H("Divergence at the centre of a cap of the three-sphere"),
        Blocks(
            Paragraph(Text(
                "Identify the three-sphere with the group SU(2), let θ be the angular distance from the identity, and let the "
                + "cap of angular radius a be the set where θ < a. The angle has density (2/π) sin²θ for normalized Haar measure, "
                + "and the irreducible character with index n is sin((n + 1)θ)/sin θ, with value n + 1 at the identity and "
                + "(-1)ⁿ(n + 1) at the antipode. These facts motivate the two definitions below. They are not proved in the "
                + "module, whose theorems concern the defined numbers.")),
            Entry("cap-coefficient", "capCoeff", "Coefficients of the cap", CoefficientFormula(),
                AssessedProvenance.FromRepo(), DescribeRole.Definition,
                "The integral of the indicator of the cap against the character with index n. The factor sin θ in the "
                + "denominator of the character cancels one of the two factors sin θ of the density."),
            Entry("cap-centre-partial-sum", "centreSum", "The partial sum at the centre", CentreFormula(),
                AssessedProvenance.FromRepo(), DescribeRole.Definition,
                "The coefficients are weighted by the values n + 1 of the characters at the identity."),
            Entry("cap-centre-asymptotic", "centreSum_asymptotic", "The oscillation at the centre", AsymptoticFormula(),
                AssessedProvenance.FromRepo(PinskyTaylor), DescribeRole.Theorem,
                "The value a = π is allowed. The cap is then the whole sphere up to one point, the factor cos(a/2) vanishes, and "
                + "the partial sums equal 1. The radius of a cap is at most π, which is why the statement stops there. The hypothesis "
                + "a > 0 is needed: for a = 0 every partial sum is 0 while the main term is 1. As a tends to 0 the amplitude (2/π) cos(a/2) tends to 2/π. "
                + "The amplitude and the error term are derived here by direct computation; the full text of the cited article was not consulted.",
                "Write s(k) for the integral of cos(kθ) from 0 to a, so that k s(k) = sin(ka) and s(0) = a. The product formula for "
                + "sines gives π capCoeff(a, n) = s(n) - s(n + 2). After multiplication by n + 1 the sum over n telescopes, and "
                + "π centreSum(a, N) = D(a) - 2 cos(a/2) sin((N + 3/2)a) - s(N + 1) + s(N + 2), where "
                + "D(a) = a + 2 (s(1) + … + s(N + 1)) is π times the ordinary Fourier partial sum of an interval on the circle at its midpoint. "
                + "Let m = N + 3/2. Then D(π) = π and the derivative of D is the Dirichlet kernel sin(mt)/sin(t/2). "
                + "Add cos(mt)/(m sin(t/2)) to D(t). The derivative of the result is cos(mt) times the derivative of 1/(m sin(t/2)), and the "
                + "latter function decreases on the interval from a to π. Since cos(mπ) = 0, this gives |D(a) - π| ≤ 2/(m sin(a/2)). "
                + "The two remaining terms s(N + 1) and s(N + 2) are at most 1/(N + 1) in modulus."),
            Entry("cap-centre-divergence", "centreSum_not_tendsto", "No limit at the centre", DivergenceFormula(),
                AssessedProvenance.FromRepo(PinskyTaylor, Taylor), DescribeRole.Theorem,
                "This holds for every radius strictly between 0 and π. The upper bound is needed, because for a = π the partial "
                + "sums are constant. The partial sums stay bounded, so the divergence is an oscillation. The effect is known as the Pinsky "
                + "phenomenon. According to their abstracts, Pinsky and Taylor study pointwise convergence and divergence of such "
                + "expansions on spheres, among other spaces, and Taylor treats the phenomenon for functions with a jump across the "
                + "boundary of a ball on compact manifolds of dimension three. Only the abstracts were read. They do not state this "
                + "theorem for caps, so it is recorded as derived here, without a claim of novelty.",
                "Suppose the partial sums converge. Since cos(a/2) is not zero, the asymptotic formula shows that v(N) = sin((N + 3/2)a) "
                + "converges to some number l. The recurrence v(N + 2) + v(N) = 2 cos(a) v(N + 1) gives l (1 - cos a) = 0, so l = 0. "
                + "The addition formula v(N + 1) = v(N) cos a + cos((N + 3/2)a) sin a then shows that cos((N + 3/2)a) also tends "
                + "to 0. This contradicts sin² + cos² = 1."),
            Entry("cap-antipode", "antipodeSum_eq", "The antipode", AntipodeFormula(),
                AssessedProvenance.FromRepo(PinskyTaylor), DescribeRole.Theorem,
                "The left-hand side is the partial sum at the antipode, where the character with index n equals (-1)ⁿ(n + 1). "
                + "For 0 < a < π the complementary radius π - a lies in the same range. The identity and the preceding theorem "
                + "therefore show by hand that the partial sums at the antipode do not converge either.",
                "For k ≥ 1 the relation sin(k(π - a)) = -(-1)ᵏ sin(ka) turns s(k) at π - a into -(-1)ᵏ s(k) at a, while s(0) becomes π - a. "
                + "Hence (-1)ⁿ capCoeff(a, n) + capCoeff(π - a, n) is 1 for n = 0 and 0 for n ≥ 1. "
                + "Multiply by n + 1 and sum."))));

    private static DocumentBlock Entry(string id, string declaration, string title, Formula formula,
        AssessedProvenance provenance, DescribeRole role, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance,
            Blocks([.. System.Linq.Enumerable.Select(paragraphs, text => Paragraph(Text(text)))]), role);

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Frac(Formula a, Formula b) => new Formula.Fraction(a, b);

    private static Formula TwoOverPi => Frac(D(2), F.Pi);
    private static Formula HalfRadius => Frac(X("a"), D(2));
    private static Formula Succ(string name) => Seq(X(name), Plus, D(1));
    private static Formula UpTo => new Formula.Subscript(Sum, Seq(D(0), Le, Sp, X("n"), Le, Sp, X("N")));
    private static Formula Coefficient => Call("capCoeff", X("a"), X("n"));
    private static Formula Centre(Formula radius) => Call("centreSum", radius, X("N"));

    private static Formula CoefficientFormula() => All("a", Real, All("n", Nat, Equal(Coefficient,
        Seq(TwoOverPi, Sp, F.Int, Underscore, Grp(D(0)), Caret, Grp(X("a")), Sp, Call("sin", F.Theta), Sp,
            Call("sin", Seq(Par(Succ("n")), Sp, F.Theta)), Sp, X("d"), F.Theta))));

    private static Formula CentreFormula() => All("a", Real, All("N", Nat, Equal(Centre(X("a")),
        Seq(UpTo, Sp, Par(Succ("n")), Sp, Coefficient))));

    private static Formula AsymptoticFormula() => All("a", Real, Imp(And(Less(D(0), X("a")), AtMost(X("a"), F.Pi)),
        All("N", Nat, AtMost(
            new Formula.Absolute(Seq(Centre(X("a")), Minus, Par(Seq(D(1), Minus, TwoOverPi, Sp, Call("cos", HalfRadius), Sp,
                Call("sin", Seq(Par(Seq(X("N"), Plus, Frac(D(3), D(2)))), Sp, X("a"))))))),
            Frac(Seq(D(2), Plus, Frac(D(2), Call("sin", HalfRadius))), Seq(F.Pi, Sp, Par(Succ("N"))))))));

    private static Formula DivergenceFormula() => All("a", Real, Imp(And(Less(D(0), X("a")), Less(X("a"), F.Pi)),
        new Formula.Not(Par(Some("L", Real, Equal(
            Seq(Lim, Underscore, Grp(X("N"), To, Sp, Infty), Sp, Centre(X("a"))), X("L")))))));

    private static Formula AntipodeFormula() => All("a", Real, All("N", Nat, Equal(
        Seq(UpTo, Sp, new Formula.Power(Par(Seq(Minus, D(1))), X("n")), Sp, Par(Succ("n")), Sp, Coefficient),
        Seq(D(1), Minus, Centre(Seq(F.Pi, Minus, X("a")))))));
}
