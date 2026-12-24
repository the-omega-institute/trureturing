using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaFiniteRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite midranks and the covariance estimate for leaf and hub classes.",
        H("The finite midrank inequality"),
        Blocks(
            Entry("midrank", "Ascending midrank", "midrank", StatementSource.WithoutFormula(),
                "The rank is one half of one plus twice the number of strictly lower scores plus the number of equal scores. The latter count includes the vertex.",
                DescribeRole.Definition),
            Entry("rank-inequality", "Positive lower bound for the rank dot product", "finite_rank_inequality",
                StatementSource.FromAuthor(Disp(Bound())),
                "All degrees are positive, the leaves outnumber or equal the hubs, and at least one leaf exists. The scores are nonnegative, zero on leaves and positive on hubs, with at least one positive score. Here n, l, h and z count all vertices, leaves, hubs and zeros. The shifted doubled centered ranks X and Y have zero degree-two contribution.",
                DescribeRole.Theorem),
            Entry("positive-spearman", "Positive Spearman correlation from the finite rank hypotheses", "spearman_pos",
                StatementSource.WithoutFormula(),
                "The dot product of the shifted doubled ranks is four times the centered midrank dot product. Its positivity gives positive centered sums of squares, positive real square-root denominator and positive correlation.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string title, string declaration,
        StatementSource statement, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            statement, AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula Bin(Formula a, FormulaBinaryOperator op, Formula b) => new Formula.Binary(a, op, b);
    private static Formula Bound()
    {
        Formula n = F.Id("n"), l = F.Id("l"), h = F.Id("h"), z = F.Id("z");
        Formula Sub(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Subtract, b);
        Formula Mul(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Multiply, b);
        Formula Add(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Add, b);
        Formula lower = Add(Mul(Mul(n, Sub(l, h)), Sub(n, z)),
            Mul(Mul(h, Sub(n, l)), Add(z, D(1))));
        Formula sum = Seq(new Formula.Subscript(F.Sum, F.Id("v")), Sp,
            Mul(Seq(F.Id("X"), Open, F.Id("v"), Close), Seq(F.Id("Y"), Open, F.Id("v"), Close)));
        return new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, lower),
            FormulaLogicOperator.And, new Formula.Relation(lower, FormulaRelationOperator.LessThanOrEqual, sum));
    }
}
