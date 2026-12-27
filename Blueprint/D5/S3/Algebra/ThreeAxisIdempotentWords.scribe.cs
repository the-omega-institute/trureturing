using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class ThreeAxisIdempotentWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/ThreeAxisIdempotentWords";

    public DocumentDefinition Create()
    {
        Formula r = F.Id("r"), three = D(3);
        return DocumentDefinition.Create(ScribeNode.Create(
            "There are 125 idempotent words on three axes over the field with four elements, and C(3, r) * 4 ^ (3 - r) of them keep exactly r axes.",
            H("The idempotent words on three axes"),
            Blocks(
                Paragraph(Text("A word is a pair (a, b) of vectors with three coordinates in the field with four elements. It acts on vectors by x ↦ a x + b, computed on each axis separately. A word is idempotent when it equals its own square, and it keeps an axis when its multiplier is 1 there.")),
                Paragraph(Text("The property idempotentKeeping(r) says that the word is idempotent and keeps exactly r axes, and count(P) = n says that exactly n words have the property P.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proofs.")),
                Law("idempotent-word-counts", "idempotent_word_counts", "There are 125 idempotent words",
                    And(Eq(C("count", F.Id("idempotent")), D(1, 2, 5)),
                        All(r, Eq(C("count", C("idempotentKeeping", r)), Times(C("binomial", three, r), Pow(D(4), Paren(Less(three, r))))))),
                    "The numbers for r = 0, 1, 2, 3 are 64, 48, 12 and 1, and their sum is 125. For larger r the binomial coefficient is 0.",
                    "The clauses are Omega.ClosedWord.Word.hasCount_idempotent and hasCount_idempotent_of_rank. They follow from the general counts of idempotent axiswise affine maps."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
