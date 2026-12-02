using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class CharTwoTernaryEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope";
    private static readonly LibraryNoteRef CFV = LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey = LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula MinimumStatement()
    {
        var k = F.Id("K");
        var a = F.Id("A");
        var mu = F.Id("mu");
        var hypotheses = And(Equal(Call("finrank", k, a), D(3)),
            And(Call("Commutative", mu), And(Call("Alternating", mu), Call("Perfect", mu))));
        var implication = new Formula.Logic(Seq(Open, hypotheses, Close),
            FormulaLogicOperator.Implies, Call("MinimumEvolutionDimensionIsSix", mu));
        return All("K", F.Id("FieldOfCharacteristicTwo"), All("A", Call("Module", k),
            All("mu", Call("LinearMap", k, a, Call("LinearMap", k, a, a)), implication)));
    }

    private static Formula WitnessStatement()
    {
        var k = F.Id("K");
        var mu = Call("ternaryProduct", k);
        var b0 = Call("e", D(0));
        var b1 = Call("e", D(1));
        var b2 = Call("e", D(2));
        Formula Product(Formula x, Formula y) => new Formula.Apply(mu, [x, y]);
        var mixed = And(Equal(Product(b0, b1), b0),
            And(Equal(Product(b0, b2), b1), Equal(Product(b1, b2), b2)));
        return All("K", F.Id("FieldOfCharacteristicTwo"),
            And(Equal(Call("finrank", k, Call("Triple", k)), D(3)),
                And(Call("Commutative", mu), And(Call("Alternating", mu), And(Call("Perfect", mu),
                    And(Seq(Open, mixed, Close), Call("MinimumEvolutionDimensionIsSix", mu)))))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every perfect alternating ternary product over a field of characteristic two has evolution embedding dimension six.",
        H("Sharp ternary evolution envelopes in characteristic two"),
        Blocks(
            Describe.Lean(DescribeId.Create("minimum-evolution-dimension-eq-six"),
                DeclarationHandle.Create(Module + ".minimum_evolution_dimension_eq_six"),
                H("The minimum dimension is six"), StatementSource.FromAuthor(Disp(MinimumStatement())),
                AssessedProvenance.FromRepo(CFV), Blocks(
                    Paragraph(Text("Let K be any field of characteristic two and let A be three-dimensional over K. "
                        + "The product mu is commutative and bilinear, every element squares to zero, and the linear span "
                        + "of all pair products is A. Here perfect describes the product span. "
                        + "The field may be imperfect. MinimumEvolutionDimensionIsSix gives an injective multiplicative "
                        + "linear map into a six-dimensional evolution algebra whose whole product span lies in the image. "
                        + "It also bounds the dimension of every finite-dimensional evolution target of an injective multiplicative "
                        + "linear map from below by six, even without the product-span condition.")),
                    Paragraph(Text("In any source basis B the three mixed products span A by bilinearity, "
                        + "commutativity and vanishing basis squares. In Definition 3.3 of Costoya, Fernández Ouaridi "
                        + "and Viruel, the output vectors of each epsilon_B representation must therefore span A, "
                        + "so at least three are necessary. Their unordered-pair construction in Remark 3.4 gives "
                        + "the matching upper bound. Thus epsilon_B is three for every B and Corollary 3.6 gives "
                        + "evolution embedding dimension six.")),
                    Paragraph(Text("Lean formalizes this consequence with an independent Frobenius proof. "
                        + "In any natural basis of the target let S send the i-th coordinate vector to the square of "
                        + "the i-th basis vector. The product is S applied to the pointwise coordinate product. "
                        + "The embedding matrix has a left inverse. Entrywise Frobenius preserves that matrix identity, "
                        + "so the three squared columns are independent and lie in the kernel of S by alternation. "
                        + "Perfection places the entire three-dimensional image of the embedding in the range of S. "
                        + "Rank-nullity gives the lower bound.")),
                    Paragraph(Text("For attainment, use the basis construction of Costoya, Fernández Ouaridi and Viruel "
                        + "in the proof of Theorem 3.5. Send coordinates (x0,x1,x2) to "
                        + "(x0,x1,x2,x0+x1,x0+x2,x1+x2). The last three basis squares are the images of "
                        + "the mixed products for the pairs 01, 02 and 12. Each of the first three basis squares "
                        + "is the image of its source square minus the two incident mixed products. The six coordinate "
                        + "vectors form a natural basis and all target products lie in the image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ternary-product-attains-six"),
                DeclarationHandle.Create(Module + ".ternary_product_attains_six"),
                H("An explicit witness for Question 3.7"), StatementSource.FromAuthor(Disp(WitnessStatement())),
                AssessedProvenance.FromRepo(CFV, Survey), Blocks(
                    Paragraph(Text("On K cubed take the coordinate basis (e0,e1,e2) and define the mixed products "
                        + "e0 e1 = e0, e0 e2 = e1, and e1 e2 = e2, with zero basis squares. "
                        + "Commutativity extends the products to both orders. In characteristic two all element "
                        + "squares vanish, and the mixed products span K cubed. "
                        + "The minimum is six, which gives n(n+1)/2 at n = 3 for each field of characteristic two. "
                        + "This formalizes a prior consequence of the published formula for Question 3.7 "
                        + "and Survey Question 42 in dimension three and characteristic two. The corresponding "
                        + "dossier is Problems/costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-char-two.md. "
                        + "Over the binary field the separate field-multiplication witness on F8 follows from "
                        + "the published symmetric bilinear rank of finite-field multiplication."))),
                DescribeRole.Theorem)), []));
}
