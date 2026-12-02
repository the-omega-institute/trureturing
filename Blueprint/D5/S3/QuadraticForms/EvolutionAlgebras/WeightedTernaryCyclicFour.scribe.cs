using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedTernaryCyclicFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour";
    private const string Digest =
        "A weighted ternary evolution algebra realizes the cyclic group of order four.";

    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);

    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);

    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);

    private static Formula Typed(Formula value, Formula type) => Seq(value, Sp, Colon, Sp, type);

    private static Formula Binder(Formula value, Formula type) => Seq(Open, Typed(value, type), Close);

    private static Formula ForAll(Formula binder, Formula body) =>
        Seq(Forall, Sp, binder, Comma, Sp, body);

    private static Formula Over(Formula ring, string structure, Formula body) =>
        ForAll(Seq(Binder(ring, Seq(Mathrm, Grp(F.Id("Type")))), Sp,
            OpenBracket, Op(structure, ring), CloseBracket), body);

    private static Formula Subtype(Formula value, Formula type, Formula property) =>
        Seq(OpenBrace, Typed(value, type), Sp, Mid, Sp, property, CloseBrace);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static DocumentBlock Result(string id, string declaration, string title, Formula formula,
        string text, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create()
    {
        var e = F.Id("e");
        var f = F.Id("f");
        var x = F.Id("x");
        var j = F.Id("J");
        var n = F.Id("n");
        var q = F.Id("q");
        var t = F.Id("t");
        var k = F.Id("k");
        var l = F.Id("l");
        var g = F.Id("g");
        var phi = Varphi;
        var ring = F.Id("R");
        var field = F.Id("K");
        var index = F.Id("I");
        var basis = Sub(F.Id("b"), ring);
        var mu = Sub(Mu, ring);
        var swap = Sub(j, ring);
        var coordinates = new Formula.TypeArrow(index, ring);
        var ringAut = Op("Aut", mu);
        var fieldAut = Op("Aut", Sub(Mu, field));
        var cyclicFour = Op("Multiplicative", Op("ZMod", D(4)));
        var finThree = Op("Fin", D(3));
        var finFour = Op("Fin", D(4));
        var partition = Op("CompleteOrthogonalIdempotents", q);
        var partitionType = new Formula.TypeArrow(finFour, ring);
        var mixture = Seq(Sub(Sum, Typed(n, finFour)), Sp,
            Grp(Seq(Apply(q, n), Sp, Cdot, Sp, Apply(Power(swap, n), x))));
        var twoUnit = Op("IsUnit", Typed(D(2), ring));
        var e0 = Sub(e, Seq(ring, Comma, D(0)));
        var e1 = Sub(e, Seq(ring, Comma, D(1)));
        var f0 = Sub(f, Seq(ring, Comma, D(0)));
        var f1 = Sub(f, Seq(ring, Comma, D(1)));
        var mixedIndices = Seq(Open, Exists, Sp, Binder(k, finThree), Sp, Binder(l, finThree),
            Comma, Sp, Apply(t, k), Sp, Neq, Sp, Apply(t, l), Close);
        var mixedProduct = ForAll(Binder(t, new Formula.TypeArrow(finThree, index)),
            new Formula.TypeArrow(mixedIndices, Equal(Apply(mu, Seq(basis, Sp, Circ, Sp, t)), D(0))));
        return DocumentDefinition.Create(ScribeNode.Create(Digest,
            H("The weighted ternary realization of the cyclic group of order four"),
            Blocks(
                Paragraph(Text(
                    "The natural basis has two core vectors and their two partners. The core edges "
                    + "from 0 to 1 and from 1 to 0 have weights 1 and −1. The block map sending "
                    + "(x,y) to (Lx+y,x) has inverse (u,v) ↦ (v,u−Lv), so the four constant products "
                    + "form a basis over every commutative coefficient ring.")),
                Paragraph(Text(
                    "The index type I is Bool ⊕ Bool, with 0 and 1 denoting false and true. "
                    + "Over R the natural basis b has vectors e and f in the first and second summands. "
                    + "The product μ acts on triples or their equivalent Fin 3-indexed tuples. "
                    + "Aut(μ) consists of the linear automorphisms preserving μ. Automorphisms act "
                    + "on coordinates through their underlying linear maps.")),
                Result("multiplication-table", "multiplication_table", "The ternary basis table",
                    Over(ring, "CommRing", And(
                        Equal(Apply(mu, e0, e0, e0), Seq(e0, Plus, f0, Plus, e1)),
                        And(Equal(Apply(mu, e1, e1, e1), Seq(e1, Plus, f1, Minus, e0)),
                            And(Equal(Apply(mu, f0, f0, f0), e0),
                                And(Equal(Apply(mu, f1, f1, f1), e1),
                                    Seq(Open, mixedProduct, Close)))))),
                    "The last equality applies to every basis tuple with two distinct indices."),
                Result("signed-square", "J_square", "The square of the signed swap",
                    Over(ring, "CommRing", ForAll(Binder(x, coordinates),
                        Equal(Apply(Power(swap, D(2)), x), Seq(Minus, x)))),
                    "The signed swap J sends e₀ to e₁, e₁ to −e₀, f₀ to f₁ and f₁ to −f₀. "
                    + "It preserves the ternary multilinear product."),
                Result("field-automorphisms", "fieldMulEquiv", "The full automorphism group over a field",
                    Over(field, "Field", new Formula.TypeArrow(
                        Seq(Open, Typed(D(2), field), Close, Sp, Neq, Sp, D(0)),
                        Subtype(phi, Op("MulEquiv", cyclicFour, fieldAut),
                            ForAll(Binder(g, cyclicFour),
                                Equal(Apply(phi, g), Power(Sub(j, field), Op("rep", g))))))),
                    "Over a field with 2 ≠ 0 the isomorphism sends a residue g to J raised to its "
                    + "representative in {0,1,2,3}. A monomial automorphism preserves the support, "
                    + "so it either fixes the paired indices or swaps both. The diagonal coefficients "
                    + "force a square-one weight and the signed edges force the relative signs. The "
                    + "nonidentity quotient element has only order-four lifts, so the scalar-sign extension is nonsplit. "
                    + "Over the two-element field J² is the identity, and the prescribed powers collide.",
                    DescribeRole.Definition),
                Result("ring-automorphisms", "unique_idempotent_mixture",
                    "The unique idempotent partition over a ring",
                    Over(ring, "CommRing", new Formula.TypeArrow(twoUnit,
                        ForAll(Binder(f, ringAut),
                            Seq(Exists, F.Bang, Sp, Binder(q, partitionType), Comma, Sp,
                                And(partition, ForAll(Binder(x, coordinates),
                                    Equal(Apply(f, x), mixture))))))),
                    "Over any commutative ring where 2 is a unit, each automorphism has a unique "
                    + "complete orthogonal idempotent family indexed by the four powers of J. "
                    + "On the original permutation corners the action is a square-one unit times "
                    + "the identity or the signed swap. If u and v are the two core coordinates of "
                    + "the image of e₀, the four coefficients in order are (u²+u)/2, (v²+v)/2, "
                    + "(u²−u)/2 and (v²−v)/2. The argument includes disconnected rings, rings "
                    + "with nilpotents and the zero ring. Over the two-element field the partitions "
                    + "supported at 0 and 2 both give the identity, so uniqueness fails."),
                Result("ring-point-equivalence", "ringPointsEquiv",
                    "Each idempotent partition gives an automorphism",
                    Over(ring, "CommRing", new Formula.TypeArrow(twoUnit,
                        Subtype(phi, Op("Equiv", Subtype(q, partitionType, partition), ringAut),
                            ForAll(Binder(q, Subtype(F.Id("r"), partitionType,
                                    Op("CompleteOrthogonalIdempotents", F.Id("r")))),
                                ForAll(Binder(x, coordinates),
                                    Equal(Apply(Apply(phi, q), x), mixture)))))),
                    "For each partition, composing with the corresponding mixture of inverse powers "
                    + "gives the identity. On the component with idempotent qₙ the map is Jⁿ, so "
                    + "multilinearity gives product preservation. The equivalence assumes 2 is a unit.",
                    DescribeRole.Definition))));
    }
}
