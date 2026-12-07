using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class KnotDeletionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Veronese/KnotDeletion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting knots acts on consecutive divided differences by a matrix with nonnegative minors.",
        H("Knot deletion and consecutive divided differences"),
        Blocks(
            Paragraph(Text(
                "For natural m, a window consists of m+1 consecutive knots in a strictly increasing "
                + "finite real grid. Write L(x,y) for the matrix of divided differences on the "
                + "windows of grid x for a family of samples y. Write TN for the property that "
                + "every square minor with increasing row and column indices has nonnegative determinant.")),
            Describe.Lean(
                DescribeId.Create("knot-deletion-preserves-nonnegative-minors"),
                DeclarationHandle.Create(Prefix + "deletionMatrix_mul_hasNonnegativeMinors"),
                H("A deletion preserves nonnegative minors"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("TN", F.Id("B")), Implies, Call("TN", Seq(F.Id("D"), F.Id("B")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a knot erased from a strictly increasing grid, D is its deletion matrix. "
                    + "Each row has nonnegative weights on at most two consecutive old windows. "
                    + "Expanding a minor of DB in its rows, repeated old rows give zero. "
                    + "Any distinct old rows with a nonzero coefficient are in increasing order, "
                    + "so their ordered minor of B is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("consecutive-divided-differences-after-deletion"),
                DeclarationHandle.Create(Prefix + "consecutive_delete"),
                H("A deletion acts on consecutive divided differences"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("L", Seq(F.Id("x"), Circ, Sp, F.Id("e")), Seq(F.Id("y"), Circ, Sp, F.Id("e"))),
                    Eq, F.Id("D"), Call("L", F.Id("x"), F.Id("y"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any family of samples on x, restriction along the skip map e deletes "
                    + "one knot. Comparing barycentric denominators on the union of the two "
                    + "neighboring windows expresses the new difference as their weighted sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("knot-subsequence-nonnegative-change-matrix"),
                DeclarationHandle.Create(Prefix + "exists_subsequenceMatrix"),
                H("An increasing subsequence has a change matrix with nonnegative minors"),
                StatementSource.FromAuthor(Disp(Seq(
                    Exists, Sp, F.Id("A"), Comma, Call("TN", F.Id("A")), Land, Forall, Sp, F.Id("y"), Comma,
                    Call("L", Seq(F.Id("x"), Circ, Sp, F.Id("e")), Seq(F.Id("y"), Circ, Sp, F.Id("e"))),
                    Eq, F.Id("A"), Call("L", F.Id("x"), F.Id("y"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural m,n,l and any strictly increasing embedding e from the indices "
                    + "of the m+l retained knots into a strictly increasing grid of m+n knots, "
                    + "there is a single l-by-n matrix A that works for every family of samples. "
                    + "Compose the matrices for omitted knots to obtain A."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("regular-grid-digit-coefficients"),
                DeclarationHandle.Create(Prefix + "exists_regularGridMatrix"),
                H("The regularly spaced change matrix consists of digit coefficients"),
                StatementSource.FromAuthor(Disp(Seq(
                    new Formula.Power(F.Id("b"), F.Id("m")), new Formula.Subscript(F.Id("A"),
                        Seq(F.Id("i"), Comma, F.Id("j"))), Eq,
                    Call("c", F.Id("b"), F.Id("m"),
                        Seq(F.Id("b"), Open, F.Id("i"), Plus, F.Id("m"), Close, Minus,
                            Open, F.Id("j"), Plus, F.Id("m"), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural m,n,l and positive natural b, suppose that every multiple bk "
                    + "with 0 ≤ k < m+l lies in the unit grid of size m+n. There is a single "
                    + "change matrix A with nonnegative ordered minors taking consecutive "
                    + "divided differences from the unit grid to the multiple-of-b grid for "
                    + "every sample family. For i in Fin l and j in Fin n its scaled entries "
                    + "are the signed-index digit coefficients c in the display."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-total-nonnegativity"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_isTotallyNonneg"),
                H("Total nonnegativity of the determining matrix"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("b"), Gt, D(0), Implies, Call("TN", F.Id("U"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural b,m,r with b positive, U is a positively scaled ordered "
                    + "submatrix of the regular-grid change matrix. Its rows select step-b window "
                    + "endpoints and its columns select unit window endpoints whose difference "
                    + "is the signed exponent defining the determining matrix."))),
                DescribeRole.Theorem))));
}
