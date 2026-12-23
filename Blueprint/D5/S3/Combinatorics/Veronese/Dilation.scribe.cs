using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class DilationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Veronese/Dilation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial dilation gives the characteristic polynomial of the full Veronese coefficient matrix.",
        H("Dilation on the full coefficient matrix"),
        Blocks(
            Paragraph(Text(
                "Let C be the full determining matrix on n positive indices for base b ≥ 1 "
                + "and digit polynomial exponent n+1. Let P_j(t) be the polynomial "
                + "binomial(t+n−j,n) for j=1,…,n. Its values at nonnegative integer t "
                + "give the coefficients of X^j/(1−X)^(n+1). These polynomials vanish at zero, "
                + "and the values at 1,…,n form a unit triangular evaluation matrix.")),
            Describe.Lean(
                DescribeId.Create("veronese-full-matrix-characteristic-polynomial"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_zero_charpoly"),
                H("Characteristic polynomial of the full matrix"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("charpoly", F.Id("C")), Eq, Product(Seq(
                        Open, F.Id("X"), Minus, BasePower(), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Selecting every bth coefficient of the generating functions represents "
                    + "dilation t ↦ bt in the basis of the P_j. The coefficient formula uses "
                    + "the identity 1−X^b = (1−X)(1+X+⋯+X^(b−1)). In the monomial basis "
                    + "the same operator is diagonal with entries b through b^n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-full-matrix-determinant"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_zero_det"),
                H("Determinant of the full matrix"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("det", F.Id("C")), Eq, Product(BasePower())))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The change to the monomial basis preserves the determinant, which is "
                    + "the product of the positive diagonal factors for every b ≥ 1, "
                    + "including the empty product when n=0."))),
                DescribeRole.Theorem))));

    private static Formula BasePower() => new Formula.Power(F.Id("b"), F.Id("j"));

    private static Formula Product(Formula body) =>
        Seq(new Formula.Subscript(Prod, Seq(F.Id("j"), Eq, D(1))), Caret, Grp(F.Id("n")), Sp, body);
}
