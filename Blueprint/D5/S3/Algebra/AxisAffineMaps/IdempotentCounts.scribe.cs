using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class IdempotentCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/IdempotentCounts";

    public DocumentDefinition Create()
    {
        Formula scalars = F.Id("K"), s = F.Id("S"), t = F.Id("T"), b = F.Id("b"), c = F.Id("c"), p = F.Id("P"), i = F.Id("i"), n = F.Id("n"), k = F.Id("k"), r = F.Id("r");
        Formula zero = D(0), one = D(1), special = And(Ne(zero, one), C("onlyTrivialIdempotents", scalars));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Idempotent axiswise affine maps over a ring whose only idempotents are zero and one: their form, their number by kept axes, and the total that characterizes such rings.",
            H("The number of idempotent axiswise affine maps"),
            Blocks(
                Paragraph(Text("An axiswise affine map has a multiplier a(i) and a shift b(i) on every axis i and sends the point x to a(i) x(i) + b(i) on this axis. The scalars are the elements of a ring K that need not be commutative. Equality of scalars is a relation that comes with the operations of the ring, and maps and points are equal when they are equal on every axis. A map is idempotent when it equals its composite with itself.")),
                Paragraph(Text("For a set S of axes and scalars b(i), the map keep(S, b) keeps the axes in S and sends every other axis i to b(i). A set of axes is a Boolean function. The statement onlyTrivialIdempotents(K) says that every scalar with e e = e is 0 or 1, and count(P) = n says that exactly n objects have the property P. The letter I stands for the set of axes. The statement booleanChoice(I) says that nonempty conditions on a Boolean, one for every axis, are met by one Boolean function on the axes. In the last two theorems the axes are finite in number, with a Boolean equality test, and n is their number.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("kept-axes-pinned-values", "kept_axes_and_pinned_values", "Every idempotent map keeps some axes and pins the others",
                    If(And(C("booleanChoice", F.Id("I")), special), And(
                        All(Vars(s, b), C("idempotent", C("keep", s, b))),
                        All(p, If(C("idempotent", p), Some(s, Eq(p, C("keep", s, C("shift", p)))))),
                        All(Vars(s, t, b, c), Same(Eq(C("keep", s, b), C("keep", t, c)),
                            And(Eq(s, t), All(i, If(No(C("mem", i, s)), Eq(C("b", i), C("c", i))))))),
                        All(Vars(s, b, r), Same(Eq(C("axesWithMultiplierOne", C("keep", s, b)), r), Eq(C("size", s), r))))),
                    "The ring and the set of axes may be infinite. The condition booleanChoice(I) holds for every finite set of axes and is used only in the second clause. The choice of the kept axes and of the values on the other axes determines the map, and every idempotent map arises in this way.",
                    "This is Omega.AxisAffine.idempotents_are_kept_axes_and_pins, applied on every single axis."),
                Law("count-by-kept-axes", "count_by_kept_axes", "The number of idempotent maps that keep r axes",
                    If(And(special, Eq(C("size", scalars), k)), All(r, Eq(
                        C("count", C("idempotentWithMultiplierOneOn", r)),
                        Times(C("binomial", n, r), Pow(k, Paren(Less(n, r))))))),
                    "The property idempotentWithMultiplierOneOn(r) says that the map is idempotent and that its multiplier is 1 on exactly r axes. For r above n the binomial coefficient is 0, so the truncated difference in the exponent does not matter.",
                    "This is Omega.AxisAffine.card_idempotents_of_rank."),
                Law("total-count-iff", "total_count_iff", "The total number characterizes the ring",
                    If(And(Lt(zero, n), Eq(C("size", scalars), k)),
                        Same(Eq(C("count", F.Id("idempotent")), Pow(Paren(Plus(one, k)), n)), special)),
                    "Over the integers modulo 6 there are four idempotent scalars, and the total number is different. Without any axis there is one map, whatever the ring is.",
                    "This is Omega.AxisAffine.card_idempotents_eq_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula No(Formula body) => new Formula.Not(body);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
