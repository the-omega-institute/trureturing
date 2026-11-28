using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.TestFunctions;

internal sealed class ExteriorDirichletEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A support-volume constraint gives a uniform lower bound for a radial nonlocal Dirichlet energy.",
        H("Exterior potential and nonlocal energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radial-complement-lower"),
                DeclarationHandle.Create(Prefix + "radial_complement_lower"),
                H("The centered interval removes the most radial mass"),
                StatementSource.FromAuthor(ExteriorStatement()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an antitone nonnegative extended kernel, a measurable set of length "
                    + "at most 2r has at least the exterior potential of the interval of radius r "
                    + "centered at any fixed observation point. Compare the interval missing from "
                    + "the support with the support lying outside the interval. The former has "
                    + "at least the measure and at least the kernel value of the latter. "
                    + "Add the common exterior region; no divergent integral is subtracted. "
                    + "This is the arbitrary-kernel version of the power-kernel exchange in "
                    + "Di Nezza, Palatucci and Valdinoci, Lemma 6.1, arXiv:1104.4345."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("twice-exterior-le-energy"),
                DeclarationHandle.Create(Prefix + "twice_exterior_le_energy"),
                H("Both cross sectors contribute"),
                StatementSource.FromAuthor(EnergyStatement(false)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a measurable complex source vanishing off S, the full symmetric pair "
                    + "energy dominates twice its squared mass weighted by the actual exterior "
                    + "potential. The S times its complement and complement times S contributions "
                    + "are equal by Tonelli and symmetry. The remaining interactions are nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("radial-energy-lower"),
                DeclarationHandle.Create(Prefix + "radial_energy_lower"),
                H("A uniform energy floor from support length"),
                StatementSource.FromAuthor(EnergyStatement(true)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The exterior comparison gives the same radial tail floor at each source "
                    + "point. Integrating it in the two-sector bound yields twice the full tail "
                    + "times the squared mass as a lower bound for the full pair energy. "
                    + "All quantities are extended nonnegative integrals, so no square-integrability "
                    + "or finite-energy assumption is hidden. The radius may be zero; zero support "
                    + "measure then forces zero extended mass. A native gamma application uses a "
                    + "positive radius and separately identifies the finite positive-shift energy."))),
                DescribeRole.Theorem)),
        []));

    private static Formula ExteriorStatement()
    {
        Formula k = F.Id("k"), s = F.Id("S"), x = F.Id("x"), r = F.Id("r");
        return Disp(ForAll([
            Bound("k", new Formula.TypeArrow(Call("NNReal"), Call("ENNReal"))),
            Bound("S", Call("Set", Call("Real"))), Bound("x", Call("Real")),
            Bound("r", Call("NNReal"))],
            Implies(All(Call("Antitone", k), Call("MeasurableSet", s), VolumeBound(s, r)),
                Le(Call("tail", k, r), Exterior(k, s, x)))));
    }

    private static Formula EnergyStatement(bool uniform)
    {
        Formula k = F.Id("k"), f = F.Id("f"), s = F.Id("S"), r = F.Id("r");
        Formula x = F.Id("x");
        Formula weightedMass = Integral(x, s,
            Multiply(Call("ofReal", Call("normSq", Apply(f, x))), Exterior(k, s, x)));
        Formula lower = uniform
            ? Multiply(D(2), Multiply(Call("tail", k, r), Call("mass", f)))
            : Multiply(D(2), weightedMass);
        Formula[] assumptions = uniform
            ? [Call("Antitone", k), Call("Measurable", f), Call("MeasurableSet", s),
                Support(f, s), VolumeBound(s, r)]
            : [Call("Measurable", k), Call("Measurable", f), Call("MeasurableSet", s), Support(f, s)];
        Formula.BoundVariable[] variables = uniform
            ? [Bound("k", new Formula.TypeArrow(Call("NNReal"), Call("ENNReal"))),
                Bound("f", new Formula.TypeArrow(Call("Real"), Call("Complex"))),
                Bound("S", Call("Set", Call("Real"))), Bound("r", Call("NNReal"))]
            : [Bound("k", new Formula.TypeArrow(Call("NNReal"), Call("ENNReal"))),
                Bound("f", new Formula.TypeArrow(Call("Real"), Call("Complex"))),
                Bound("S", Call("Set", Call("Real")))];
        return Disp(ForAll(variables,
            Implies(All(assumptions), Le(lower, Call("energy", k, f)))));
    }

    private static Formula Exterior(Formula k, Formula s, Formula x) =>
        Integral(F.Id("y"), Call("complement", s), Call("radial", k, x, F.Id("y")));

    private static Formula VolumeBound(Formula s, Formula r) =>
        Le(Call("volume", s), Call("ofReal", Multiply(D(2),
            Seq(Open, r, Colon, Sp, Call("Real"), Close))));

    private static Formula Integral(Formula x, Formula domain, Formula body) =>
        Call("lintegral", Call("restrict", Call("volume"), domain),
            Seq(Open, x, Colon, Sp, Call("Real"), Sp, Mapsto, Sp, body, Close));

    private static Formula Support(Formula f, Formula s) => ForAll([Bound("x", Call("Real"))],
        Implies(new Formula.Not(new Formula.Relation(F.Id("x"), FormulaRelationOperator.MemberOf, s)),
            new Formula.Relation(Apply(f, F.Id("x")), FormulaRelationOperator.Equal, D(0))));

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula Apply(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (int i = clauses.Length - 2; i >= 0; --i)
            result = new Formula.Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
