using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class LayeredCycleParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a finite carrier, the row maximum forces an exit from the even layer, and the ordered return map gives odd cycle support.",
        H("Parity of layered permutation cycles"),
        Blocks(
            Node("layers", "Row and slot coordinates", "Layers", StatementSource.WithoutFormula(),
                "For a type A, the data are natural-valued row and slot maps and a predicate for even sites. "
                + "Sites with the same parity, row and slot are equal.", DescribeRole.Definition),
            Node("layer-steps", "Transitions between layers", "Step",
                StatementSource.FromAuthor(StepFormula()),
                "There are four conditions according to the parity of the endpoints. On the even layer the row can stay or rise by one "
                + "while the integer difference between row and slot increases by one. "
                + "On the odd layer the row can stay or fall by one while slot decreases by one. "
                + "An even-to-odd step goes from slot zero to an odd site in the same row whose slot plus one equals that row. "
                + "An odd-to-even step goes from slot zero "
                + "to the diagonal of the same row or the previous row.", DescribeRole.Definition),
            Node("odd-cycle", "A layered cycle has odd support", "odd_card_support_of_layered_cycle",
                StatementSource.FromAuthor(OddCycleFormula()),
                "Let c be a cycle on a finite type with decidable equality. Require the step relation at every moved point of c. "
                + "The maximum row over the finite carrier bounds the integer difference between row and slot. "
                + "This forces a visit to an odd site within the maximum row plus the starting slot plus one steps. "
                + "The first return to the even diagonal defines a map on starting sites. Compare forward even traces and backward odd traces "
                + "at common levels. The backward trace ends at a row equal to the exit level and rises by at most one per step, "
                + "so its row at each level is at least that level. Disjoint traces force the return map to preserve the strict row order. "
                + "It therefore fixes each start. "
                + "At a start, the first return has length twice the exit level plus one, giving the support cardinality.", DescribeRole.Theorem),
            Node("positive-sign", "Positive sign from the layer rules", "sign_eq_one_of_layered_support",
                StatementSource.FromAuthor(SignFormula()),
                "Let rho and sigma be permutations of a finite type with decidable equality, and let B be integer-valued on pairs of sites. "
                + "Assume rho has sign one, every B(sigma(a), a) is nonzero, and every nonloop pair u, v with B(rho(v), u) nonzero satisfies the step relation. "
                + "Each cycle factor of the relative permutation inherits the step rule at its moved sites. Every such factor has odd support "
                + "and sign one, so sigma has sign one.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string name, StatementSource statement,
        string prose, DescribeRole role) => Describe.Lean(
            DescribeId.Create("layered-cycle-parity-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), statement, AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula StepFormula()
    {
        Formula a = F.Id("A"), d = F.Id("D"), u = F.Id("u"), v = F.Id("v");
        var rowU = Call("row", d, u);
        var rowV = Call("row", d, v);
        var slotU = Call("slot", d, u);
        var slotV = Call("slot", d, v);
        var evenU = Call("even", d, u);
        var evenV = Call("even", d, v);
        var down = And(Le(rowV, rowU), Le(rowU, Add(rowV, D(1))));
        var up = And(Le(rowU, rowV), Le(rowV, Add(rowU, D(1))));
        var evenEven = Implies(And(evenU, evenV),
            And(up, Eq(Add(rowV, slotU), Add(Add(rowU, slotV), D(1)))));
        var evenOdd = Implies(And(evenU, Not(evenV)),
            And(Eq(slotU, D(0)), And(Eq(rowV, rowU), Eq(Add(slotV, D(1)), rowU))));
        var oddOdd = Implies(And(Not(evenU), Not(evenV)),
            And(down, Eq(Add(slotV, D(1)), slotU)));
        var oddEven = Implies(And(Not(evenU), evenV),
            And(Eq(slotU, D(0)), And(Eq(slotV, rowV), down)));
        var rules = And(And(evenEven, evenOdd), And(oddOdd, oddEven));
        return Disp(All("A", Name("Type"), All("D", Call("Layers", a), All("u", a, All("v", a,
            Logic(Call("Step", d, u, v), FormulaLogicOperator.Iff, rules))))));
    }

    private static Formula OddCycleFormula()
    {
        Formula a = F.Id("A"), d = F.Id("D"), c = F.Id("c"), s = F.Id("s");
        var step = All("s", a, Implies(Rel(s, FormulaRelationOperator.MemberOf, Call("support", c)),
            Call("Step", d, s, new Formula.Apply(c, [s]))));
        return Disp(FiniteLayers(All("c", Call("Perm", a), Implies(Call("IsCycle", c),
            Implies(step, Call("Odd", Call("card", Call("support", c))))))));
    }

    private static Formula SignFormula()
    {
        Formula a = F.Id("A"), d = F.Id("D"), b = F.Id("B");
        Formula rho = F.Id("rho"), sigma = F.Id("sigma"), u = F.Id("u"), v = F.Id("v");
        var positive = Eq(Call("sign", rho), D(1));
        var supported = All("u", a, Ne(new Formula.Apply(b, [new Formula.Apply(sigma, [u]), u]), D(0)));
        var steps = All("u", a, All("v", a, Implies(Ne(u, v), Implies(
            Ne(new Formula.Apply(b, [new Formula.Apply(rho, [v]), u]), D(0)),
            Call("Step", d, u, v)))));
        var conclusion = Implies(positive, Implies(supported, Implies(steps, Eq(Call("sign", sigma), D(1)))));
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        return Disp(FiniteLayers(All("rho", Call("Perm", a), All("sigma", Call("Perm", a),
            All("B", new Formula.TypeArrow(a, new Formula.TypeArrow(a, integers)), conclusion)))));
    }

    private static Formula FiniteLayers(Formula body)
    {
        var a = F.Id("A");
        return All("A", Name("Type"), Implies(Call("Fintype", a), Implies(Call("DecidableEq", a),
            All("D", Call("Layers", a), body))));
    }

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula All(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), type, body);
    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Not(Formula x) => Seq(F.Neg, Paren(x));
    private static Formula Logic(Formula x, FormulaLogicOperator operation, Formula y) =>
        new Formula.Logic(Paren(x), operation, Paren(y));
    private static Formula Implies(Formula x, Formula y) => Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula And(Formula x, Formula y) => Logic(x, FormulaLogicOperator.And, y);
    private static Formula Rel(Formula x, FormulaRelationOperator operation, Formula y) =>
        new Formula.Relation(x, operation, y);
    private static Formula Eq(Formula x, Formula y) => Rel(x, FormulaRelationOperator.Equal, y);
    private static Formula Ne(Formula x, Formula y) => Rel(x, FormulaRelationOperator.NotEqual, y);
    private static Formula Le(Formula x, Formula y) => Rel(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
}
