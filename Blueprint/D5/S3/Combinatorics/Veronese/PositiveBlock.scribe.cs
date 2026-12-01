using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class PositiveBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Veronese determining matrices have positive principal minors and primitive compounds.",
        H("Principal minors and compounds of determining blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-positive-principal-minors"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_principal_minor_pos"),
                H("Strict positivity of principal minors"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("det", new Formula.Subscript(F.Id("U"), Seq(F.Id("I"), Comma, F.Id("I")))),
                    Gt, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let b ≥ 1 be a natural base and take m=n+1. Knot deletion gives total "
                    + "nonnegativity of the full matrix. Its determinant is the product of the dilation factors. "
                    + "For any tail U and strictly increasing list I of its indices, composing "
                    + "I with the tail embedding makes its principal minor a principal minor "
                    + "of the nonsingular full matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-primitive-compounds"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_compound_primitive"),
                H("Every compound is primitive"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("b"), Geq, D(2), Land, Sp, F.Id("k"), Leq, Call("size", F.Id("U")),
                    Implies, Call("Primitive", new Formula.Subscript(F.Id("Compound"), F.Id("k")),
                        F.Id("U"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 2 and m=n+1, the kth compound of U has nonnegative entries, "
                    + "positive diagonal entries, and positive transitions for any collision-free "
                    + "move of one selected index to an adjacent index. Increasing k-tuples "
                    + "therefore communicate by moves through the first k indices. The positive "
                    + "diagonal permits a common walk length, giving a positive power."))),
                DescribeRole.Theorem))));
}
