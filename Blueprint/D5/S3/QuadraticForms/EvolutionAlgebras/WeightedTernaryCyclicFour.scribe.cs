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
        var g = F.Id("g");
        var phi = F.Id("p");
        var mu = F.Id("m");
        var e0 = Sub(e, D(0));
        var e1 = Sub(e, D(1));
        var f0 = Sub(f, D(0));
        var f1 = Sub(f, D(1));
        return DocumentDefinition.Create(ScribeNode.Create(Digest,
            H("The weighted ternary realization of the cyclic group of order four"),
            Blocks(
                Paragraph(Text(
                    "The natural basis has two core vectors and their two partners. The core edges "
                    + "from 0 to 1 and from 1 to 0 have weights 1 and −1. The block map sending "
                    + "(x,y) to (Lx+y,x) has inverse (u,v) ↦ (v,u−Lv), so the four constant products "
                    + "form a basis over every commutative coefficient ring.")),
                Result("multiplication-table", "multiplication_table", "The ternary basis table",
                    Seq(Equal(Apply(mu, e0, e0, e0), Seq(e0, Plus, f0, Plus, e1)), Comma, Sp,
                        Equal(Apply(mu, e1, e1, e1), Seq(e1, Plus, f1, Minus, e0)), Comma, Sp,
                        Equal(Apply(mu, f0, f0, f0), e0), Comma, Sp,
                        Equal(Apply(mu, f1, f1, f1), e1), Comma, Sp,
                        new Formula.Logic(Op("mixed", t), FormulaLogicOperator.Implies,
                            Equal(Apply(mu, t), D(0)))),
                    "The last equality applies to every basis tuple with two distinct indices."),
                Result("signed-square", "J_square", "The square of the signed swap",
                    Equal(Apply(Power(j, D(2)), x), Seq(Minus, x)),
                    "The signed swap J sends e₀ to e₁, e₁ to −e₀, f₀ to f₁ and f₁ to −f₀. "
                    + "It preserves the ternary multilinear product."),
                Result("field-automorphisms", "fieldMulEquiv", "The full automorphism group over a field",
                    Seq(phi, Colon, Sp, Sub(F.Id("C"), D(4)), Sp, Sim, Sp, Op("Aut", mu), Comma, Sp,
                        Seq(Forall, Sp, g, Comma, Sp, Equal(Apply(phi, g), Power(j, Op("rep", g))))),
                    "Over a field with 2 ≠ 0 the isomorphism sends a residue g to J raised to its "
                    + "representative in {0,1,2,3}. A monomial automorphism preserves the support, "
                    + "so it either fixes the paired indices or swaps both. The diagonal coefficients "
                    + "force a square-one weight and the signed edges force the relative signs. The "
                    + "nonidentity quotient element has only order-four lifts, so the scalar-sign extension is nonsplit.",
                    DescribeRole.Definition),
                Result("ring-automorphisms", "unique_idempotent_mixture",
                    "The unique idempotent partition over a ring",
                    Seq(Exists, Sp, F.Bang, Sp, q, Comma, Sp,
                        new Formula.Logic(Op("Partition", q), FormulaLogicOperator.And,
                            Seq(Forall, Sp, x, Comma, Sp, Equal(Apply(f, x), Seq(Sub(Sum, n), Sp,
                                Grp(Multiply(Apply(q, n), Apply(Power(j, n), x)))))))),
                    "Over any commutative ring where 2 is a unit, each automorphism has a unique "
                    + "complete orthogonal idempotent family indexed by the four powers of J. "
                    + "On the original permutation corners the action is a square-one unit times "
                    + "the identity or the signed swap. If u and v are the two core coordinates of "
                    + "the image of e₀, the four coefficients in order are (u²+u)/2, (v²+v)/2, "
                    + "(u²−u)/2 and (v²−v)/2. The argument includes disconnected rings, rings "
                    + "with nilpotents and the zero ring."),
                Result("ring-point-equivalence", "ringPointsEquiv",
                    "Each idempotent partition gives an automorphism",
                    Seq(Op("Partitions", D(4)), Sp, Sim, Sp, Op("Aut", mu), Comma, Sp,
                        Equal(Apply(Apply(phi, q), x), Seq(Sub(Sum, n), Sp,
                            Grp(Multiply(Apply(q, n), Apply(Power(j, n), x)))))),
                    "For each partition, composing with the corresponding mixture of inverse powers "
                    + "gives the identity. On the component with idempotent qₙ the map is Jⁿ, so "
                    + "multilinearity gives product preservation. The equivalence assumes 2 is a unit.",
                    DescribeRole.Definition))));
    }
}
