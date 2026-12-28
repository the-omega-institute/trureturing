using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class MapsThroughPointDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint";

    public DocumentDefinition Create()
    {
        Formula e = F.Id("e"), f = F.Id("f"), g = F.Id("g"), c = F.Id("c"), P = F.Id("P"), x = F.Id("x");
        Formula y = F.Id("y"), z = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over a ring with central idempotent elements these elements form a Boolean algebra, and the idempotent axiswise affine maps fixing a given point correspond to the families of them, with composition as meet and sums of images as join.",
            H("Idempotent elements and the idempotent maps through a point"),
            Blocks(
                Paragraph(Text("A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The image im(P) is the set of all values of P.")),
                Paragraph(Text("The idempotent elements of the ring are assumed to commute with every element. In a commutative ring this always holds. The join of e and f is e + f − ef.")),
                Paragraph(Text("For a point c and a family e of ring elements, through(c, e) is the map with the multipliers eᵢ and the shifts (1 − eᵢ)cᵢ. Products, joins and complements of families are taken on each axis.")),
                Paragraph(Text("The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("central-idempotents-boolean", "idempotent_elements_boolean", "Idempotent elements form a Boolean algebra",
                    All(Vars(e, f, g), If(And(Eq(Times(e, e), e), Eq(Times(f, f), f)), And(Eq(Times(D(0), D(0)), D(0)), Eq(Times(D(1), D(1)), D(1)), Eq(Times(D(0), e), D(0)), Eq(Times(e, D(1)), e), Eq(Times(Paren(Times(e, f)), Paren(Times(e, f))), Times(e, f)), Eq(Times(C("join", e, f), C("join", e, f)), C("join", e, f)), Eq(Times(Minus(D(1), e), Minus(D(1), e)), Minus(D(1), e)), If(And(Eq(Times(e, f), e), Eq(Times(f, e), f)), Eq(e, f)), If(And(Eq(Times(e, f), e), Eq(Times(f, g), f)), Eq(Times(e, g), e)), Same(Eq(Times(g, Paren(Times(e, f))), g), And(Eq(Times(g, e), g), Eq(Times(g, f), g))), Same(Eq(Times(C("join", e, f), g), C("join", e, f)), And(Eq(Times(e, g), e), Eq(Times(f, g), f))), Eq(Times(e, C("join", f, g)), C("join", Times(e, f), Times(e, g))), Eq(Times(e, Minus(D(1), e)), D(0)), Eq(C("join", e, Minus(D(1), e)), D(1))))),
                    "The order is ef = e. The clauses say in turn that 0 and 1 are idempotent, that 0 is the least and 1 the greatest element, that the three operations stay among the idempotent elements, that the order is antisymmetric and transitive, that ef is the greatest lower bound and the join the least upper bound, that the meet distributes over the join, and that 1 − e is the complement. The element g is arbitrary.",
                    "This combines Omega.RingOps.Laws.idempotents_boolean with the ring laws for zero and one."),
                Law("axis-maps-through-point", "maps_through_point_boolean", "Idempotent maps that fix a point",
                    All(Vars(c), And(All(Vars(e), If(Eq(Times(e, e), e), And(Eq(Times(C("through", c, e), C("through", c, e)), C("through", c, e)), Eq(C("act", C("through", c, e), c), c)))), All(Vars(e, f), Same(Eq(C("through", c, e), C("through", c, f)), Eq(e, f))), All(Vars(P), If(And(Eq(Times(P, P), P), Eq(C("act", P, c), c)), Some(Vars(e), And(Eq(Times(e, e), e), Eq(C("through", c, e), P))))), All(Vars(e, f), If(And(Eq(Times(e, e), e), Eq(Times(f, f), f)), And(Eq(C("through", c, Times(e, f)), Times(C("through", c, e), C("through", c, f))), Eq(C("through", c, Minus(D(1), e)), C("map", Minus(D(1), e), Times(e, c))), Same(Eq(Times(e, f), e), C("subset", C("im", C("through", c, e)), C("im", C("through", c, f)))), Eq(C("im", C("through", c, Times(e, f))), C("intersection", C("im", C("through", c, e)), C("im", C("through", c, f)))), All(Vars(z), Same(C("inImage", C("through", c, C("join", e, f)), z), Some(Vars(x, y), And(C("inImage", C("through", c, e), x), C("inImage", C("through", c, f), y), Eq(z, Minus(Plus(x, y), c))))))))))),
                    "Here e and f are families with one element on each axis. The last clause describes the image of the join. The theorem also states that ef, the join and 1 − e are again families of idempotent elements.",
                    "This is Omega.AxisAffine.through_boolean."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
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
