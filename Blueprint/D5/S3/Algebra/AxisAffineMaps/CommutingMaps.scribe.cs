using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class CommutingMapsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/CommutingMaps";

    public DocumentDefinition Create()
    {
        Formula P = F.Id("P"), Q = F.Id("Q"), i = F.Id("i"), e = F.Id("e"), f = F.Id("f"), r = F.Id("r");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Two idempotent axiswise affine maps over an arbitrary ring commute exactly when their multipliers commute and their images meet, and four statements about all idempotent maps each hold exactly when idempotent ring elements are central; two different elements e and f with e f = f and f e = e give two idempotent maps with the same image that do not commute.",
            H("Commuting idempotent axiswise affine maps"),
            Blocks(
                Paragraph(Text("A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The multiplier of P on the axis i is also written a(P, i). The image im(P) is the set of all values of P. The word meets(P, Q) means that the two images have a common point.")),
                Paragraph(Text("The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("axis-maps-commute", "commute_iff_images_meet", "When two idempotent maps commute",
                    All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), And(Same(Eq(Times(P, Q), Times(Q, P)), And(All(Vars(i), Eq(Times(C("a", P, i), C("a", Q, i)), Times(C("a", Q, i), C("a", P, i)))), C("meets", P, Q))), If(All(Vars(i), Eq(Times(C("a", P, i), C("a", Q, i)), Times(C("a", Q, i), C("a", P, i)))), Same(C("meets", P, Q), Eq(C("im", Times(P, Q)), C("intersection", C("im", P), C("im", Q)))))))),
                    "The first clause does not assume that the multipliers commute.",
                    "The clauses are Omega.AxisAffine.commute_iff and meets_iff_range_comp."),
                Law("axis-maps-central-idempotents", "central_idempotents_equivalences", "Four statements equivalent to central idempotents",
                    And(Same(All(Vars(e, r), If(Eq(Times(e, e), e), Eq(Times(e, r), Times(r, e)))), All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), If(Eq(C("im", P), C("im", Q)), Eq(P, Q))))), Same(All(Vars(e, r), If(Eq(Times(e, e), e), Eq(Times(e, r), Times(r, e)))), All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), If(C("meets", P, Q), Eq(Times(P, Q), Times(Q, P)))))), Same(All(Vars(e, r), If(Eq(Times(e, e), e), Eq(Times(e, r), Times(r, e)))), All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), Eq(Times(Paren(Times(P, Q)), Paren(Times(P, Q))), Times(P, Q))))), Same(All(Vars(e, r), If(Eq(Times(e, e), e), Eq(Times(e, r), Times(r, e)))), All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), Eq(Times(Paren(Times(P, Q)), P), Times(P, Q)))))),
                    "There is at least one axis. The left side of each equivalence says that every idempotent ring element commutes with every element.",
                    "This is Omega.AxisAffine.central_idempotents_tfae."),
                Law("axis-maps-same-image", "same_image_without_commuting", "Two maps with one image that do not commute",
                    All(Vars(e, f), If(And(Eq(Times(e, f), f), Eq(Times(f, e), e), Ne(e, f)), And(Eq(Times(C("scale", e), C("scale", e)), C("scale", e)), Eq(Times(C("scale", f), C("scale", f)), C("scale", f)), Eq(C("im", C("scale", e)), C("im", C("scale", f))), Eq(C("im", Times(C("scale", e), C("scale", f))), C("intersection", C("im", C("scale", e)), C("im", C("scale", f)))), Ne(Times(C("scale", e), C("scale", f)), Times(C("scale", f), C("scale", e)))))),
                    "There is at least one axis, and scale(e) multiplies every coordinate by e. So the image condition alone does not imply that two idempotent maps commute.",
                    "This is Omega.AxisAffine.same_image_not_commuting."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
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
