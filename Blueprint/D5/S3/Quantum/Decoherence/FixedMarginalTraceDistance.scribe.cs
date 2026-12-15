using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class FixedMarginalTraceDistanceDocument : IScribeDocumentDefinition
{
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));

    private const string Module = "D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distance to a prescribed pure environment state with the actual system marginal retained.",
        H("Trace distance under fixed-marginal environment reset"),
        Blocks(
            Item("lower_endpoint", "Leakage and the lower distance endpoint", LowerEndpoint(),
                "The comparison density is the product of the actual system marginal and the projector "
                + "onto the prescribed environment vector. The gap between distance and leakage is the "
                + "positive Jordan mass on the retained support plus the negative Jordan mass on its complement."),
            Item("distance_at_leakage_endpoints", "Zero and complete leakage", LeakageEndpoints(),
                "At zero leakage the complementary projection annihilates the density. At complete leakage "
                + "the lower bound meets the unit upper bound for distances between densities."),
            Item("singleton_environment", "One-dimensional environment", SingletonEnvironment(),
                "The prescribed vector spans the environment. Every joint density has zero leakage and "
                + "zero distance to its reset."),
            Item("singleton_environment_region", "Attainment in a one-dimensional environment",
                SingletonRegion(),
                "A retained product direction gives a joint density in every nonempty system. Its leakage "
                + "and distance are both zero, the only coordinates in this dimension regime."),
            Item("lower_endpoint_attainable", "Attainment of the lower distance endpoint",
                LowerAttainment(),
                "For every leakage in the closed unit interval, choose an environment vector orthogonal "
                + "to the reference vector. A mixture of the two projectors with the specified weights "
                + "and a fixed pure system factor has zero retained-to-escaped coherence."))));

    private static DocumentBlock Item(string declaration, string title, Formula formula, string explanation) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula LowerEndpoint()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), x = F.Id("X");
        Formula e = Call("leakage", a, x), d = Call("distance", a, x);
        Formula p = Call("retained", a);
        Formula cross = Mul(Mul(p, Call("matrix", x)), Paren(Sub(D(1), p)));
        return AllStates(s, b, a, x, And(Le(D(0), e), And(Le(e, D(1)), And(Le(e, d),
            Iff(EqTo(d, e), EqTo(cross, D(0)))))));
    }

    private static Formula LeakageEndpoints()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), x = F.Id("X");
        Formula e = Call("leakage", a, x);
        return AllStates(s, b, a, x, Implies(
            new Formula.Logic(EqTo(e, D(0)), FormulaLogicOperator.Or, EqTo(e, D(1))),
            EqTo(Call("distance", a, x), e)));
    }

    private static Formula SingletonEnvironment()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), x = F.Id("X");
        return AllStates(s, b, a, x,
            Implies(Call("Subsingleton", b),
                And(EqTo(Call("leakage", a, x), D(0)), EqTo(Call("distance", a, x), D(0)))));
    }

    private static Formula SingletonRegion()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a");
        Formula e = F.Id("e"), d = F.Id("d");
        return All([Bound("S", F.Id("Type")), Bound("E", F.Id("Type")),
                    Bound("a", new Formula.TypeArrow(b, Complex)), Bound("e", Real), Bound("d", Real)],
            Implies(Scope(s, b, a, And(Call("Nonempty", s), Call("Subsingleton", b))),
                Iff(Attainable(s, b, a, e, d), And(EqTo(e, D(0)), EqTo(d, D(0))))));
    }

    private static Formula LowerAttainment()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), e = F.Id("e");
        return All([Bound("S", F.Id("Type")), Bound("E", F.Id("Type")),
                    Bound("a", new Formula.TypeArrow(b, Complex)), Bound("e", Real)],
            Implies(Scope(s, b, a, And(Call("Nonempty", s), Call("Nontrivial", b))),
                Iff(Attainable(s, b, a, e, e), And(Le(D(0), e), Le(e, D(1))))));
    }

    private static Formula Attainable(Formula s, Formula b, Formula a, Formula e, Formula d)
    {
        Formula x = F.Id("X");
        return new Formula.BindMany(FormulaQuantifier.Exists, [Bound("X", Density(s, b))],
            And(EqTo(Call("leakage", a, x), e), EqTo(Call("distance", a, x), d)));
    }

    private static Formula AllStates(Formula s, Formula b, Formula a, Formula x, Formula body) =>
        All([Bound("S", F.Id("Type")), Bound("E", F.Id("Type")),
             Bound("a", new Formula.TypeArrow(b, Complex)), Bound("X", Density(s, b))],
            Implies(And(FiniteCoordinates(s, b), Call("UnitVector", a)),
                body));

    private static Formula Scope(Formula s, Formula b, Formula a, Formula extra) =>
        And(And(FiniteCoordinates(s, b), Call("UnitVector", a)), extra);

    private static Formula FiniteCoordinates(Formula s, Formula b) =>
        And(And(Call("Fintype", s), Call("Fintype", b)),
            And(Call("DecidableEq", s), Call("DecidableEq", b)));

    private static Formula Density(Formula s, Formula b) =>
        Call("DensityState", Call("Product", s, b));
    private static Formula Paren(Formula expression) => Seq(Open, expression, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Iff, Paren(right));
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Implies, right);
    private static Formula EqTo(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
}
