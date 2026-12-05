using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class PfaffianAuthorMatchingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The one-based Pfaffian convention.",
        H("The one-based Pfaffian convention"),
        Blocks(Describe.Lean(
            DescribeId.Create("comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching.pfaffian_oneBased"),
            H("The one-based Pfaffian convention"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each natural half-order k and each natural-indexed matrix w over a commutative ring, restrict w to labels 1 through 2k. The shift sends each zero-based rank i to i+1. The inverse follows the unique edge incident to each label. Each term preserves its product and crossing sign."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var w = F.Id("w");
        var boardSize = new Formula.Binary(F.D(2), FormulaBinaryOperator.Multiply, k);
        return F.Disp(Eq(Call("Pf", Call("Shift", w)), Call("PfOnInterval", boardSize, w)));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
