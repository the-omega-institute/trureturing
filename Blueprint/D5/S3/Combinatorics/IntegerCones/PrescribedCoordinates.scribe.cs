using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerCones;

internal sealed class PrescribedCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates";

    public DocumentDefinition Create()
    {
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vp = F.Id("p");
        Formula vv = F.Id("v");
        Formula vx = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact conditions for each negative value of a coordinate among the integer solutions of seven linear inequalities with two prescribed numbers.",
            H("Solutions with a prescribed first coordinate and excess"),
            Blocks(
                Paragraph(Text("For an integer vector v = (a, b, c, d, e) let ex(v) = 3(b + c) + 4d + 5e be its excess. adm(v) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative. sol(v, m, x) says that adm(v) holds, the first coordinate of v is m and ex(v) = x.")),
                Paragraph(Text("The functions a, b, c and d give the first four coordinates of a vector, and neg(v) says that some coordinate of v is negative. All numbers are integers. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("second-or-third-coordinate-negative-iff", "second_or_third_coordinate_negative_iff", "Negative second or third coordinates",
                    All(Vars(vm, vp, vx), If(Le(D(1), vp), And(Same(Some(vv, And(C("sol", vv, vm,
                        vx), Eq(C("b", vv), Neg(vp)))), And(Le(D(0), vm), Le(Times(D(4), vp), vx),
                        Not(And(Eq(vp, D(1)), Eq(vx, D(6)))))), Same(Some(vv, And(C("sol", vv, vm, vx),
                        Eq(C("c", vv), Neg(vp)))), And(Le(D(0), vm), Le(Times(D(4), vp), vx),
                        Not(And(Eq(vp, D(1)), Eq(vx, D(6))))))))),
                    "Exchanging the second and the third coordinate keeps the conditions.",
                    "These are Omega.SevenInequalities.second_eq_neg_iff and third_eq_neg_iff."),
                Law("fourth-coordinate-negative-iff", "fourth_coordinate_negative_iff", "Negative fourth coordinates",
                    All(Vars(vm, vk, vx), If(Le(D(1), vk), Same(Some(vv, And(C("sol", vv, vm, vx),
                        Eq(C("d", vv), Neg(vk)))), And(Le(vk, vm), Le(Times(D(3), vk), Times(D(2),
                        vx)), Not(And(Eq(vk, D(1)), Or(Eq(vx, D(3)), Eq(vx, D(6))))), Not(And(Eq(vk,
                        D(2)), Eq(vx, D(5)))))))),
                    "The three exceptional pairs satisfy both inequalities, but no solution has them.",
                    "This is Omega.SevenInequalities.fourth_eq_neg_iff."),
                Law("solution-exists-iff", "solution_exists_iff", "Which first coordinates and excesses occur",
                    All(Vars(vm, vx), Same(Some(vv, C("sol", vv, vm, vx)), And(Le(D(0), vm),
                        Or(Or(Eq(vx, D(0)), And(Eq(vx, D(2)), Le(D(1), vm))), Le(D(3), vx))))),
                    "The excess one does not occur, and the excess two needs a positive first coordinate.",
                    "This is Omega.SevenInequalities.feasible_iff."),
                Law("nonnegative-coordinates-forced-iff", "nonnegative_coordinates_forced_iff", "When all solutions have nonnegative coordinates",
                    All(Vars(vm, vx), Same(And(Some(vv, C("sol", vv, vm, vx)), All(vv, If(C("sol",
                        vv, vm, vx), Not(C("neg", vv))))), And(Le(D(0), vm), Or(Eq(vx, D(0)),
                        And(Or(Eq(vm, D(0)), Eq(vm, D(1))), Or(Eq(vx, D(3)), Eq(vx, D(6)))))))),
                    "The first condition on the left excludes the pairs for which no solution exists.",
                    "This is Omega.SevenInequalities.forces_nonnegative_iff."),
                Law("solutions-of-excess-three-and-six", "solutions_of_excess_three_and_six", "The solutions of excess three and six",
                    All(vv, If(Le(C("a", vv), D(1)), And(Same(And(C("adm", vv), Eq(C("ex", vv),
                        D(3))), And(Le(D(0), C("a", vv)), Or(Eq(vv, C("vec", C("a", vv), D(1), D(0),
                        D(0), D(0))), Eq(vv, C("vec", C("a", vv), D(0), D(1), D(0), D(0)))))),
                        Same(And(C("adm", vv), Eq(C("ex", vv), D(6))), And(Le(D(0), C("a", vv)),
                        Or(Or(Eq(vv, C("vec", C("a", vv), D(2), D(0), D(0), D(0))), Eq(vv, C("vec",
                        C("a", vv), D(1), D(1), D(0), D(0)))), Eq(vv, C("vec", C("a", vv), D(0), D(2),
                        D(0), D(0))))))))),
                    "vec(a, b, c, d, e) is the vector with these coordinates.",
                    "These are Omega.SevenInequalities.excess_three_iff and excess_six_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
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
