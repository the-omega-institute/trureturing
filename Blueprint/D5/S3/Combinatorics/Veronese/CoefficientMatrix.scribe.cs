using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class CoefficientMatrixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Veronese/CoefficientMatrix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact support and positive powers of Veronese determining matrices.",
        H("Veronese determining matrices"),
        Blocks(
            Paragraph(Text(
                "For natural b and m, let c(b,m,e) be the coefficient of X to the power e in "
                + "the mth power of the sum of the first b monomials. It is zero at negative "
                + "integer indices. For natural r, let U be the real matrix on the finite "
                + "index set of size m minus r minus one, using truncated subtraction. "
                + "Its entry at zero-based i,j is c(b,m,b(r+i+1)−(r+j+1)). Let C be U at r=0.")),
            Describe.Lean(
                DescribeId.Create("veronese-digit-coefficient-support"),
                DeclarationHandle.Create(Prefix + "digitCoefficient_pos_iff"),
                H("Exact support of the digit coefficients"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(0), Lt, Call("c", F.Id("b"), F.Id("m"), F.Id("e")), Iff,
                    D(0), Leq, Sp, F.Id("e"), Land, Sp,
                    F.Id("e"), Leq, Sp, F.Id("m"), Open, F.Id("b"), Minus, D(1), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 1 the upper bound is the degree bound. For a nonnegative e "
                    + "within the degree bound, remove a digit equal to the smaller of e "
                    + "and b−1 and continue with the remaining m−1 digits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-tail"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_eq_submatrix"),
                H("The determining matrix is a principal tail"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("U"), Eq, new Formula.Subscript(F.Id("C"), Seq(F.Id("I"), Comma, F.Id("I")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural b,m,r, the ordered list I in the full matrix is obtained "
                    + "by adding r to each zero-based index of U. Restricting both indices "
                    + "of C along that list gives the signed exponent defining U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-band"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_band_pos"),
                H("The three central diagonals are positive"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("b"), Geq, D(2), Land, Sp, F.Id("i"), Leq, Sp, F.Id("j"), Plus, D(1),
                    Land, Sp, F.Id("j"), Leq, Sp, F.Id("i"), Plus, D(1),
                    Implies, Sp, new Formula.Subscript(F.Id("U"), Seq(F.Id("i"), Comma, F.Id("j"))), Gt, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For indices i and j of U, the two one-step inequalities put the signed "
                    + "digit index between zero and m(b−1). This includes the smallest base b=2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-positive-powers"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_pow_pos"),
                H("Positive entries in powers of the determining matrix"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("b"), Geq, D(2), Land, Sp, F.Id("n"), Geq, Sp,
                    F.Id("m"), Minus, F.Id("r"), Minus, D(2), Implies,
                    new Formula.Subscript(Seq(Open, new Formula.Power(F.Id("U"), F.Id("n")), Close),
                        Seq(F.Id("i"), Comma, F.Id("j"))), Gt, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here m−r−2 uses truncated subtraction. A product term can move one "
                    + "position at a time from i to j and use diagonal factors for any extra "
                    + "steps. Every factor on this path is positive, and the other terms are "
                    + "nonnegative. The conclusion holds for all indices i and j of U."))),
                DescribeRole.Theorem))));
}
