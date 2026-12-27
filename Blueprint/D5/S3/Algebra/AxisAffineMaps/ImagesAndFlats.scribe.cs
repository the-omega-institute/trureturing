using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class ImagesAndFlatsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats";

    public DocumentDefinition Create()
    {
        Formula P = F.Id("P"), Q = F.Id("Q"), E = F.Id("E"), J = F.Id("J"), x = F.Id("x"), a = F.Id("a");
        Formula i = F.Id("i"), e = F.Id("e"), t = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Images of axiswise affine maps over an arbitrary ring, namely membership and inclusion for idempotent maps, the exact condition for a bijection with the coordinate flats, and the maps whose image is the image of an idempotent map.",
            H("Images of idempotent axiswise affine maps"),
            Blocks(
                Paragraph(Text("A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The image im(P) is the set of all values of P.")),
                Paragraph(Text("The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.")),
                Paragraph(Text("A coordinate flat is the set of all points with prescribed values on some of the axes. The prescribed axes are given by a function J from the axes to the Booleans. The word bijection means that the image of every idempotent map is a flat, that idempotent maps with the same image are equal, and that every flat is the image of an idempotent map.")),
                Paragraph(Text("The word choice(Ring) means that a choice of a ring element for every axis can be made on all axes at once.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("axis-images-fixed-points", "image_of_idempotent", "The image of an idempotent map",
                    All(Vars(Q), If(Eq(Times(Q, Q), Q), And(All(Vars(x), Same(C("inImage", Q, x), Eq(C("act", Q, x), x))), All(Vars(P), Same(C("subset", C("im", P), C("im", Q)), Eq(Times(Q, P), P)))))),
                    "In the second clause P need not be idempotent.",
                    "The clauses are Omega.AxisAffine.mem_range_act_iff and range_subset_iff."),
                Law("axis-images-bijection-splitting", "image_bijection_iff_splitting", "When images and flats correspond",
                    Same(F.Id("bijection"), All(Vars(a), If(All(Vars(i), Eq(Times(Sub(a, i), Sub(a, i)), Sub(a, i))), Some(Vars(J), All(Vars(i), And(If(C("J", i), Eq(Sub(a, i), D(0))), If(Not(C("J", i)), Eq(Sub(a, i), D(1))))))))),
                    "On the right a runs through all families of idempotent ring elements, and J is a function to the Booleans. Nothing is assumed about the ring or the axes.",
                    "This is Omega.AxisAffine.range_bijOn_axis_flats_iff_marked."),
                Law("axis-images-bijection", "image_bijection_iff", "The criterion on the ring alone",
                    And(If(Some(Vars(t), All(Vars(a), Same(Eq(C("t", a), F.Id("true")), Eq(a, D(0))))), Same(F.Id("bijection"), All(Vars(e), If(Eq(Times(e, e), e), Or(Eq(e, D(0)), Eq(e, D(1))))))), If(F.Id("finitelyManyAxes"), Same(F.Id("bijection"), All(Vars(e), If(Eq(Times(e, e), e), Or(Eq(e, D(0)), Eq(e, D(1)))))))),
                    "There is at least one axis. In the first clause t is a Boolean test for zero in the ring, and the axes are arbitrary. In the second clause the ring is arbitrary, and the axes are numbered by the numbers below some n.",
                    "The clauses are Omega.AxisAffine.range_bijOn_axis_flats_iff with zeroOneMarked_of_test and with zeroOneMarked_of_axisChoice."),
                Law("axis-images-regular", "idempotent_with_same_image_iff", "When a map has the image of an idempotent map",
                    All(Vars(P), And(Same(Some(Vars(E), And(Eq(Times(E, E), E), Eq(C("im", E), C("im", P)))), Some(Vars(x), All(Vars(i), Eq(Times(Times(Sub(a, i), Sub(x, i)), Sub(a, i)), Sub(a, i))))), If(C("choice", F.Id("Ring")), Same(Some(Vars(E), And(Eq(Times(E, E), E), Eq(C("im", E), C("im", P)))), All(Vars(i), Some(Vars(x), Eq(Times(Times(Sub(a, i), x), Sub(a, i)), Sub(a, i)))))), If(F.Id("finitelyManyAxes"), C("choice", F.Id("Ring"))))),
                    "The elements aᵢ are the multipliers of P. In the first clause x is a family, in the second one a single element that may depend on the axis.",
                    "The clauses are Omega.AxisAffine.exists_idempotent_range_iff and exists_idempotent_range_iff_axiswise and Omega.FiniteCount.HasNumbering.axisChoice."))));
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
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sub(Formula body, Formula index) => new Formula.Subscript(body, index);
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
