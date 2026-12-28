using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class IdempotentCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion";

    public DocumentDefinition Create()
    {
        Formula P = F.Id("P"), Q = F.Id("Q"), R = F.Id("R"), x = F.Id("x"), i = F.Id("i"), e = F.Id("e");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Composition of axiswise affine maps over an arbitrary ring, the criterion for such a map to equal its own square, and the rings over which these maps only keep or pin axes.",
            H("Idempotent axiswise affine maps over an arbitrary ring"),
            Blocks(
                Paragraph(Text("A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The multiplier and the shift of P on the axis i are also written a(P, i) and b(P, i).")),
                Paragraph(Text("The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("axis-maps-composition", "composition_of_actions", "The product is the composite of the actions",
                    And(All(Vars(P, Q, x), Eq(C("act", Times(P, Q), x), C("act", P, C("act", Q, x)))), All(Vars(P, Q, R), Eq(Times(Paren(Times(P, Q)), R), Times(P, Paren(Times(Q, R))))), All(Vars(P, Q), Same(Eq(P, Q), All(Vars(x), Eq(C("act", P, x), C("act", Q, x)))))),
                    "The right factor acts first. The last clause says that a map is determined by its values.",
                    "The clauses are Omega.AxisAffine.act_comp, comp_assoc and same_iff_act."),
                Law("axis-maps-idempotent", "idempotent_iff", "When a map is idempotent",
                    All(Vars(P), Same(Eq(Times(P, P), P), All(Vars(i), And(Eq(Times(C("a", P, i), C("a", P, i)), C("a", P, i)), Eq(Times(C("a", P, i), C("b", P, i)), D(0)))))),
                    "The condition is checked on each axis separately.",
                    "This is Omega.AxisAffine.idempotent_iff."),
                Law("axis-maps-keep-or-pin", "keep_or_pin_iff", "When every idempotent map keeps or pins each axis",
                    Same(All(Vars(P), Same(Eq(Times(P, P), P), All(Vars(i), Or(And(Eq(C("a", P, i), D(1)), Eq(C("b", P, i), D(0))), Eq(C("a", P, i), D(0)))))), All(Vars(e), If(Eq(Times(e, e), e), Or(Eq(e, D(0)), Eq(e, D(1)))))),
                    "There is at least one axis. An axis with the multiplier one and the shift zero is kept, and an axis with the multiplier zero is pinned to its shift.",
                    "This is Omega.AxisAffine.keep_or_pin_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.Or, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
