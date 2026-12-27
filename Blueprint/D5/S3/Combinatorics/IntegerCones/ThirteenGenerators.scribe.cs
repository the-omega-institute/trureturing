using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerCones;

internal sealed class ThirteenGeneratorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerCones/ThirteenGenerators";

    public DocumentDefinition Create()
    {
        Formula vS = F.Id("S");
        Formula ve1 = F.Id("e1");
        Formula ve3 = F.Id("e3");
        Formula ve3b = F.Id("e3b");
        Formula ve4 = F.Id("e4");
        Formula ve5 = F.Id("e5");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vl = F.Id("l");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vt = F.Id("t");
        Formula vu = F.Id("u");
        Formula vub = F.Id("ub");
        Formula vv = F.Id("v");
        Formula vvb = F.Id("vb");
        Formula vw = F.Id("w");
        Formula vwb = F.Id("wb");
        Formula vx = F.Id("x");
        Formula vz = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Seventeen linear inequalities on five integers follow from seven independent ones, and the integer solutions are the sums of exactly thirteen indecomposable vectors.",
            H("Seventeen inequalities on five integers and thirteen generators"),
            Blocks(
                Paragraph(Text("For an integer vector x = (a, b, c, d, e) let read(i, x) be its product with the row i of a fixed table of seventeen integer rows, and let ord(x) = a + 3b + 3c + 4d + 5e be the first of these readings. adm(x) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative. cond(j, x) is one of these seven numbers.")),
                Paragraph(Text("atom(i) is one of the vectors e1 = (1,0,0,0,0), e3 = (0,1,0,0,0), e3b = (0,0,1,0,0), e4 = (0,0,0,1,0), e5 = (0,0,0,0,1), t = (1,1,1,-1,0), u = (0,-1,1,1,0), ub = (0,1,-1,1,0), v = (0,-1,1,0,1), vb = (0,1,-1,0,1), w = (1,1,0,-1,1), wb = (1,0,1,-1,1) and z = (2,1,1,-2,1). comb(n) is their sum with the natural multiplicities n(i), and neg(x) says that some coordinate of x is negative. a(x) and e(x) are the first and the last coordinate of x.")),
                Paragraph(Text("The origin of the seventeen rows plays no part in the statements. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("seventeen-readings-iff-seven", "seventeen_readings_iff_seven", "Seven of the seventeen conditions suffice",
                    All(vx, Same(All(vi, Le(D(0), C("read", vi, vx))), C("adm", vx))),
                    "The seven readings are among the seventeen.",
                    "This is Omega.SevenInequalities.readings_nonneg_iff."),
                Law("seven-conditions-independent", "seven_conditions_independent", "None of the seven conditions can be dropped",
                    All(vj, Some(vx, And(Eq(C("cond", vj, vx), Neg(D(1))), All(vk, If(Ne(vk, vj),
                        Le(D(0), C("cond", vk, vx))))))),
                    "So no six of the seven conditions imply the remaining one.",
                    "This is Omega.SevenInequalities.basic_irredundant."),
                Law("admissible-iff-sum-of-thirteen", "admissible_iff_sum_of_thirteen", "The solutions are the sums of thirteen vectors",
                    And(All(vx, Same(C("adm", vx), Some(vn, Eq(vx, C("comb", vn))))), All(vx,
                        If(C("adm", vx), Eq(C("comb", C("mult", vx)), vx))), Some(Vars(vn, vm),
                        And(Eq(C("comb", vn), C("comb", vm)), Ne(C("n", ve4), C("m", ve4))))),
                    "mult(x) is an explicit list of thirteen multiplicities computed from the coordinates of x.",
                    "These are Omega.SevenInequalities.admissible_iff_combination, combination_multiplicity and combination_not_injective."),
                Law("thirteen-are-the-indecomposables", "thirteen_are_the_indecomposables", "The thirteen vectors are the indecomposable solutions and lie in every generating set",
                    And(All(vx, Same(C("indec", vx), Some(vi, Eq(vx, C("atom", vi))))), All(vS,
                        If(And(All(vx, If(C("member", vx, vS), C("adm", vx))), All(vx, If(C("adm", vx),
                        Some(vl, And(C("within", vl, vS), Eq(vx, C("total", vl))))))), All(vi,
                        C("member", C("atom", vi), vS))))),
                    "indec(x) says that x is a nonzero solution that is not a sum of two nonzero solutions, within(l, S) that all entries of the list l belong to S, and total(l) is their sum. With the previous theorem this makes the thirteen vectors the unique smallest generating set.",
                    "These are Omega.SevenInequalities.indecomposable_iff_atom and atom_mem_generating_set."),
                Law("solutions-of-low-order", "solutions_of_low_order", "The solutions of low order",
                    All(vx, And(If(And(C("adm", vx), Le(C("ord", vx), D(2))), Eq(vx, Times(C("ord",
                        vx), C("atom", ve1)))), Same(And(C("adm", vx), Eq(C("ord", vx), D(3))),
                        Or(Or(Or(Eq(vx, Times(D(3), C("atom", ve1))), Eq(vx, C("atom", ve3))), Eq(vx,
                        C("atom", ve3b))), Eq(vx, C("atom", vt)))), Same(And(C("adm", vx), C("neg",
                        vx), Le(C("ord", vx), D(4))), Or(Or(Or(Eq(vx, C("atom", vt)), Eq(vx,
                        Plus(C("atom", vt), C("atom", ve1)))), Eq(vx, C("atom", vu))), Eq(vx, C("atom",
                        vub)))))),
                    "The clauses concern the orders up to two, the order three, and the solutions of order at most four with a negative coordinate.",
                    "These are Omega.SevenInequalities.eq_of_order_le_two, order_three_iff and negative_of_order_le_four_iff."),
                Law("solutions-with-first-coordinate-zero", "solutions_with_first_coordinate_zero", "The solutions with first coordinate zero",
                    All(vx, And(Same(And(C("adm", vx), Eq(C("a", vx), D(0))), Some(vn, And(Eq(vx,
                        C("comb", vn)), Eq(C("n", ve1), D(0)), Eq(C("n", vt), D(0)), Eq(C("n", vw),
                        D(0)), Eq(C("n", vwb), D(0)), Eq(C("n", vz), D(0))))), If(And(C("adm", vx),
                        Eq(C("a", vx), D(0)), C("neg", vx)), And(Le(D(4), C("ord", vx)),
                        Same(Eq(C("ord", vx), D(4)), Or(Eq(vx, C("atom", vu)), Eq(vx, C("atom",
                        vub)))))))),
                    "These are the sums of the remaining eight vectors.",
                    "These are Omega.SevenInequalities.first_zero_iff and order_of_negative_of_first_zero."),
                Law("solutions-with-last-coordinate-zero", "solutions_with_last_coordinate_zero", "The solutions with last coordinate zero",
                    All(vx, Same(And(C("adm", vx), Eq(C("e", vx), D(0))), Some(vn, And(Eq(vx,
                        C("comb", vn)), Eq(C("n", ve5), D(0)), Eq(C("n", vv), D(0)), Eq(C("n", vvb),
                        D(0)), Eq(C("n", vw), D(0)), Eq(C("n", vwb), D(0)), Eq(C("n", vz), D(0)))))),
                    "These are the sums of the remaining seven vectors.",
                    "This is Omega.SevenInequalities.last_zero_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
