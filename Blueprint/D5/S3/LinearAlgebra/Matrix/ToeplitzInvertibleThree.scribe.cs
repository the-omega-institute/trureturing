using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class ToeplitzInvertibleThreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/garciamarco2025toeplitzfactors");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every invertible complex three-by-three matrix is an ordered product of three invertible ordinary Toeplitz matrices.",
        H("Three invertible Toeplitz factors"),
        Blocks(
            Theorem("invertible-toeplitz-factorization", "exists_invertible_toeplitz_factorization",
                "Invertible factors in the original order", Factorization(),
                Paragraph(Text(
                    "A scalar matrix factors as the identity, the matrix itself, and the identity. "
                    + "For a nonscalar matrix, subtract its right multiplication by one weighted cyclic "
                    + "shift from its left multiplication by another. The determinant of the displacement "
                    + "is bilinear in the two shift weights. The proof chooses weights that make it "
                    + "vanish and uses simultaneous reversal of rows and columns in the constant nonzero case. "
                    + "On the equal-weight branch, it excludes finitely many exceptional cube roots.")),
                Paragraph(Text(
                    "The spectral tests permit invertible outer Toeplitz factors from the column space "
                    + "and the normalized bottom rows of the displacement. Four interior entries recover "
                    + "the middle Toeplitz factor. It is invertible because the input and the two outer "
                    + "factors are invertible. Simultaneous reversal preserves Toeplitzness, "
                    + "invertibility, and factor order."))),
            Theorem("ordered-toeplitz-product", "exists_ordered_toeplitz_product",
                "The rank-three branch in list order", OrderedProduct(),
                Paragraph(Text(
                    "Rank three is equivalent to invertibility for these square matrices. "
                    + "The list contains the left, middle, and right factors in that order. "
                    + "All three are ordinary Toeplitz and invertible."))))));

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement,
        params DocumentBlock[] proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(proof), DescribeRole.Theorem);

    private static Formula Factorization()
    {
        var a = Id("A");
        var left = Id("L");
        var middle = Id("T");
        var right = Id("H");
        var product = Equal(a, Multiply(Multiply(left, middle), right));
        var units = And(Apply("IsUnit", left), And(Apply("IsUnit", middle), And(Apply("IsUnit", right), product)));
        var conditions = And(Apply("IsOrdinaryToeplitz", left),
            And(Apply("IsOrdinaryToeplitz", middle), And(Apply("IsOrdinaryToeplitz", right), units)));
        var factors = Bind(F.Exists, F.Seq(left, F.Comma, middle, F.Comma, right), Mat, conditions);
        return Bind(F.Forall, a, Mat, Logic(Apply("IsUnit", a), FormulaLogicOperator.Implies, factors));
    }

    private static Formula OrderedProduct()
    {
        var a = Id("A");
        var rank = Equal(Apply("rank", a), Num(3));
        return Bind(F.Forall, a, Mat, Logic(rank, FormulaLogicOperator.Implies, Ordered(a, Num(3), true)));
    }

    private static Formula Ordered(Formula a, Formula k, bool invertible)
    {
        var f = Id("F");
        var i = Id("i");
        var indices = Apply("Fin", k);
        Formula fi = new Formula.Apply(f, [i]);
        var toeplitz = Bind(F.Forall, i, indices, Apply("IsOrdinaryToeplitz", fi));
        var product = Equal(a, Apply("prod", Apply("ofFn", f)));
        var conditions = invertible ? And(toeplitz, And(Bind(F.Forall, i, indices, Apply("IsUnit", fi)), product))
            : And(toeplitz, product);
        return Bind(F.Exists, f, F.Seq(indices, F.Sp, F.To, F.Sp, Mat), conditions);
    }

    private static Formula Mat => new Formula.Power(F.Seq(F.Mathbb, F.Grp(Id("C"))),
        F.Seq(Num(3), F.Times, Num(3)));

    private static Formula Bind(Formula quantifier, Formula variables, Formula type, Formula body) =>
        F.Seq(quantifier, F.Sp, Group(F.Seq(variables, F.Colon, F.Sp, type)), F.Comma, F.Sp, Group(body));

    private static Formula Group(Formula body) => F.Seq(F.Open, body, F.Close);

    private static Formula Logic(Formula left, FormulaLogicOperator operation, Formula right) =>
        new Formula.Logic(Group(left), operation, Group(right));

    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(Id(name))), [.. arguments]);
}
