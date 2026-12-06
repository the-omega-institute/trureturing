using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class CrossingDominanceNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Crossing dominance and endpoint normalization.",
        H("Crossing dominance and endpoint normalization"),
        Blocks(Describe.Lean(
            DescribeId.Create("comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization.paddedMixedDifference_nonneg"),
            H("Crossing dominance and endpoint normalization"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The weight w is on Fin (m+2) and satisfies crossing dominance, which includes positivity and symmetry and bounds the crossing product by both the adjacent and the nested products. For p < q in Fin m, the endpoint-normalized interior B(w) has nonnegative padded mixed differences, including at the first row and last column."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var w = F.Id("w");
        var p = F.Id("p");
        var q = F.Id("q");
        return F.Disp(F.Seq(Call("CrossingDominant", w), F.Comma, F.Sp,
            new Formula.Relation(p, FormulaRelationOperator.LessThan, q), F.Sp, F.To, F.Sp,
            Le(F.D(0), Call("PaddedDifference", Call("B", w), p, q))));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
