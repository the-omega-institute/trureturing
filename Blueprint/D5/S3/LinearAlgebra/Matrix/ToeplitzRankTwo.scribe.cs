using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class ToeplitzRankTwoDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/garciamarco2025toeplitzfactors");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every rank-two complex three-by-three matrix is a product of three ordinary Toeplitz matrices.",
        H("Three Toeplitz factors in rank two"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-toeplitz-factors"),
            DeclarationHandle.Create(Module + ".exists_toeplitz_factorization"),
            H("Factorization of every rank-two complex matrix of size three"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Each factor has equal entries at adjacent positions on any diagonal. "
                    + "The product uses ordinary matrix multiplication in the displayed order. "
                    + "Proposition 4.5 of García-Marco, Márquez-Corbella and Seco gives "
                    + "four factors for this rank stratum.")),
                Paragraph(Text(
                    "When all four outer rows and columns are nonzero, choose a basis of the "
                    + "two-dimensional row space whose second vector ends with the first "
                    + "coordinate of the first vector. Avoiding specified lines ensures the "
                    + "two coefficients used as divisors are nonzero. The first and last rows "
                    + "of the right factor are these basis vectors. Multiplication by the "
                    + "first two factors forms their prescribed row combinations.")),
                Paragraph(Text(
                    "When the first row vanishes, write the remaining rows as u and v. "
                    + "For a cyclic shift C, the residual row v minus q times u minus uC "
                    + "specifies an invertible circulant for some q in {0, 1, 2, 3}, provided "
                    + "the right kernel avoids the Fourier lines. Their three eigenvalue "
                    + "conditions give a nonzero polynomial of degree at most three in q. "
                    + "Conjugating by diag(1, 2, 4) moves any exceptional kernel away from "
                    + "those lines and preserves the Toeplitz diagonal equalities. After "
                    + "right multiplication by the inverse circulant, the residual gives "
                    + "the two overlaps needed for the middle Toeplitz factor. The left "
                    + "factor is the lower shift plus q times its square.")),
                Paragraph(Text(
                    "Simultaneous reversal of rows and columns maps Toeplitz factors to "
                    + "Toeplitz factors and keeps their order in the product. It moves a zero "
                    + "last row to the first row. Transposition carries either zero outer "
                    + "column to a zero outer row and reverses factor order. A zero middle "
                    + "row or column is permitted in each applicable branch."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula size = Call("Fin", D(3));
        Formula matrix = Call("Matrix", size, size, Seq(Mathbb, Grp(F.Id("C"))));
        Formula a = F.Id("A"), l = F.Id("L"), v = F.Id("V"), r = F.Id("R");
        Formula product = Multiply(Multiply(l, v), r);
        Formula factors = And(Call("IsOrdinaryToeplitz", l),
            And(Call("IsOrdinaryToeplitz", v), And(Call("IsOrdinaryToeplitz", r), Equal(a, product))));
        Formula exists = Bind(Exists, l, matrix, Bind(Exists, v, matrix, Bind(Exists, r, matrix, factors)));
        Formula hypothesis = Equal(Call("rank", a), D(2));
        return Bind(Forall, a, matrix, new Formula.Logic(Group(hypothesis), FormulaLogicOperator.Implies, Group(exists)));
    }

    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Group(Seq(name, Colon, Sp, type)), Comma, Sp, Group(body));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Group(Formula body) => Seq(Open, body, Close);
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.And, Group(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
