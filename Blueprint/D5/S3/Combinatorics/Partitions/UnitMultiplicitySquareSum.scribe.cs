using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class UnitMultiplicitySquareSumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/UnitMultiplicitySquareSum";

    public DocumentDefinition Create()
    {
        Formula vm = F.Id("m");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Positive integer multiplicities are all one exactly when the sum of their squares is less than their total plus two, and this bound is sharp.",
            H("The sum of the squares of positive multiplicities"),
            Blocks(
                Paragraph(Text("Let m be a finite list of positive integers. total(m) is the sum of its entries and squares(m) the sum of their squares. ones(m) says that all entries are one, which includes the empty list, and cons(2, m) is the list m with one more entry two.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proofs.")),
                Law("multiplicities-one-iff-square-sum-lt", "multiplicities_one_iff_square_sum_lt", "A sharp threshold for multiplicity one",
                    And(All(vm, Same(C("ones", vm), Lt(C("squares", vm), Plus(C("total", vm),
                        D(2))))), All(vm, If(C("ones", vm), Eq(C("squares", C("cons", D(2), vm)),
                        Plus(C("total", C("cons", D(2), vm)), D(2)))))),
                    "The second clause shows that the number two cannot be replaced by a greater one.",
                    "These are Omega.SquareMultiplicity.all_one_iff_squares_lt and squares_of_one_double."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
