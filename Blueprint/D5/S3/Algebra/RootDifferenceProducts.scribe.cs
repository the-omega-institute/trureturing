using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class RootDifferenceProductsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/RootDifferenceProducts";

    public DocumentDefinition Create()
    {
        Formula vb = F.Id("b");
        Formula ve = F.Id("e");
        Formula vl = F.Id("l");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vt = F.Id("t");
        Formula vx = F.Id("x");
        Formula vz = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The discriminant of two lists of roots together is the product of both discriminants and the square of the product of all differences between the lists.",
            H("Products of root differences and two families of close roots"),
            Blocks(
                Paragraph(Text("For a finite list l of elements of a commutative ring let disc(l) be the product of the squared differences over all pairs of positions in l, and cross(l, m) the product of all differences between an entry of l and an entry of m. join(l, m) is the two lists together. val(l, x) = cross(x, l) is the value at x of the monic polynomial with the roots l.")),
                Paragraph(Text("For integers m and n the list first(m, n) has the entries n - m and 3n, and second(m, n) has the entries n + m and 5n. For h = m/n they are n times the roots 1 - h, 3 and 1 + h, 5. pow(k, l) is the sum of the k-th powers of the entries of l.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("discriminant-of-two-lists", "discriminant_of_two_lists", "The discriminant of two lists together",
                    All(Vars(vl, vm), And(Eq(C("disc", C("join", vl, vm)), Times(Times(C("disc",
                        vl), C("disc", vm)), Pow(C("cross", vl, vm), D(2)))), All(vx, Eq(C("val",
                        C("join", vl, vm), vx), Times(C("val", vl, vx), C("val", vm, vx)))))),
                    "Entries may repeat, within a list and between the lists.",
                    "These are Omega.RootLists.discriminant_append and value_append."),
                Law("split-pair-difference-product", "split_pair_difference_product", "The product of the differences between two lists",
                    All(Vars(vm, vn), And(Eq(C("cross", C("first", vm, vn), C("second", vm, vn)),
                        Neg(Times(Times(Times(D(4), Times(vm, vn)), Plus(Times(D(4), vn), vm)),
                        Minus(Times(D(2), vn), vm)))), If(And(Le(D(0), vm), Le(Times(D(4), vm), vn)),
                        Le(Times(D(1, 1, 9), Times(vm, Pow(vn, D(2)))), Times(Times(D(1, 6), vm),
                        Times(Plus(Times(D(4), vn), vm), Minus(Times(D(2), vn), vm))))))),
                    "After division by powers of n this says that the product is -4h(4 + h)(2 - h) and that its absolute value is at least 119h/4 for h between 0 and 1/4.",
                    "These are Omega.SplitPair.crossProduct_eq and crossProduct_lower."),
                Law("split-pair-power-sums", "split_pair_power_sums", "The power sums of the single lists and of both",
                    All(Vars(vm, vn), And(Eq(C("pow", D(1), C("first", vm, vn)), Minus(Times(D(4),
                        vn), vm)), Eq(C("pow", D(2), C("first", vm, vn)), Plus(Minus(Times(D(1, 0),
                        Pow(vn, D(2))), Times(D(2), Times(vm, vn))), Pow(vm, D(2)))), Eq(C("pow", D(1),
                        C("second", vm, vn)), Plus(Times(D(6), vn), vm)), Eq(C("pow", D(2), C("second",
                        vm, vn)), Plus(Plus(Times(D(2, 6), Pow(vn, D(2))), Times(D(2), Times(vm, vn))),
                        Pow(vm, D(2)))), Eq(C("pow", D(1), C("both", vm, vn)), Times(D(1, 0), vn)),
                        Eq(C("pow", D(2), C("both", vm, vn)), Plus(Times(D(3, 6), Pow(vn, D(2))),
                        Times(D(2), Pow(vm, D(2))))), Eq(C("pow", D(3), C("both", vm, vn)), Times(vn,
                        Plus(Times(D(1, 5, 4), Pow(vn, D(2))), Times(D(6), Pow(vm, D(2)))))),
                        Eq(C("pow", D(4), C("both", vm, vn)), Plus(Plus(Times(D(7, 0, 8), Pow(vn,
                        D(4))), Times(D(1, 2), Times(Pow(vm, D(2)), Pow(vn, D(2))))), Times(D(2),
                        Pow(vm, D(4))))))),
                    "both(m, n) is the join of the two lists. The power sums of the join have no term of first order in m, those of the single lists have one.",
                    "These are Omega.SplitPair.separate_powerSums and joint_powerSums."),
                Law("double-root-within-every-budget", "double_root_within_every_budget", "No budget separates a double root from two roots",
                    And(All(Vars(ve, vz, vt), And(Eq(Minus(Pow(vz, D(2)), C("split", ve, vz)),
                        Pow(ve, D(2))), Eq(Minus(C("split", ve, Plus(vz, vt)), C("split", ve, vz)),
                        Minus(Pow(Plus(vz, vt), D(2)), Pow(vz, D(2)))), Eq(C("split", ve, vz),
                        Times(Minus(vz, ve), Plus(vz, ve))))), All(vb, If(Lt(D(0), vb), Some(ve,
                        And(Lt(D(0), ve), Le(Times(ve, ve), vb), Ne(ve, Neg(ve))))))),
                    "split(e, z) = z^2 - e^2. The numbers b and e in the last clause are rational.",
                    "These are Omega.DoubleRootBudget.comparison and budget_does_not_separate."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
