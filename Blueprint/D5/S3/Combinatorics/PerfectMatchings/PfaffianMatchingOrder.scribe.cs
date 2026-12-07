using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class PfaffianMatchingOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic transport of the Pfaffian.",
        H("Cyclic transport of the Pfaffian"),
        Blocks(Describe.Lean(
            DescribeId.Create("comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder.pfaffian_rotate"),
            H("Cyclic transport of the Pfaffian"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let k be a natural half-order, w a symmetric matrix over a commutative ring on Fin (2k), and c a natural cut with c ≤ 2k. Rotate reindexes both matrix coordinates by the inverse cyclic permutation. Rotation preserves the crossing count of each reoriented matching and its unsigned product, so the signed sum is invariant."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var w = F.Id("w");
        var c = F.Id("c");
        var k = F.Id("k");
        var boardSize = new Formula.Binary(F.D(2), FormulaBinaryOperator.Multiply, k);
        return F.Disp(F.Seq(new Formula.Relation(c, FormulaRelationOperator.LessThanOrEqual, boardSize),
            F.Sp, F.Land, F.Sp, Call("Symmetric", w), F.Sp, F.To, F.Sp,
            Eq(Call("Pf", Call("Rotate", w, c)), Call("Pf", w))));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
