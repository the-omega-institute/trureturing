using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class PrincipalMinorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every principal minor of a nonsingular totally nonnegative matrix is positive.",
        H("Positive principal minors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("totally-nonnegative-nonsingular-principal-minors"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/PrincipalMinors.principal_minor_pos"),
                H("Principal minors of a nonsingular totally nonnegative matrix"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("det", new Formula.Subscript(F.Id("A"), Seq(F.Id("I"), Comma, F.Id("I")))),
                    Gt, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be a real square matrix on Fin n whose ordered minors are "
                        + "nonnegative, and assume its determinant is nonzero. Let I be the "
                        + "index list of any strictly increasing map from Fin k to Fin n.")),
                    Paragraph(Text(
                        "The first diagonal entry is positive by nonsingularity and the "
                        + "two-by-two inequalities. The Schur complement at that pivot "
                        + "is nonsingular and has nonnegative minors by the bordered "
                        + "determinant formula. Induct on size, using index reversal to "
                        + "retain an end pivot when omitting the first index."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("totally-nonnegative-single-slot-minors"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/PrincipalMinors.almost_principal_minor_pos"),
                H("Strict positivity for a single changed index"),
                StatementSource.FromAuthor(Disp(Seq(
                    new Formula.Subscript(F.Id("A"), Seq(F.Id("i"), Comma, F.Id("j"))),
                    Gt, D(0), Implies,
                    Call("det", new Formula.Subscript(F.Id("A"), Seq(F.Id("I"), Comma, F.Id("J")))),
                    Gt, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonsingular totally nonnegative A, take increasing lists I and J "
                    + "of the same size, agreeing at every position except possibly one. "
                    + "Let i and j be the indices at that position. Retaining a common end "
                    + "pivot in a Schur complement preserves the required positivity by "
                    + "the two-by-two minor inequalities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("totally-nonnegative-primitive-compounds"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/PrincipalMinors.compound_primitive"),
                H("Primitive compounds from positive neighbors"),
                StatementSource.FromAuthor(Disp(Seq(Call("Primitive",
                    new Formula.Subscript(F.Id("Compound"), F.Id("k")), F.Id("A"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume that A is a nonsingular totally nonnegative real square matrix "
                    + "on Fin n and that both entries between each pair of consecutive indices "
                    + "are positive. For every natural k ≤ n, the kth compound on the "
                    + "increasing k-tuples is primitive. Reduce each tuple to the least tuple "
                    + "one step at a time. Each such move gives a positive minor in both "
                    + "directions, and each positive principal minor supplies a loop."))),
                DescribeRole.Theorem))));
}
