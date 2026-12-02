using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class BinaryMinimumRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained minimum rank of exact graph-pattern full-spark matrices over the binary field.",
        H("The binary full-spark minimum rank"),
        Blocks(
            Describe.Lean(DescribeId.Create("binary-rank-formula"),
                DeclarationHandle.Create(Owner + "binaryMinimumRankFormula"), H("Rank formula"),
                StatementSource.FromAuthor(RankFormula()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formula first assigns zero to an edgeless graph. "
                    + "It assigns one to every other complete graph. For the remaining graphs "
                    + "it gives the vertex count minus one if the binary Laplacian has corank "
                    + "one, and the vertex count otherwise."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("binary-corank-one"),
                DeclarationHandle.Create(Owner + "binary_corank_one_feasible_iff"),
                H("Corank-one feasibility"), StatementSource.FromAuthor(CorankOne()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a graph with at least one vertex, a full-spark "
                    + "matrix of corank one has the all-ones vector in its kernel. The graph "
                    + "fixes all off-diagonal entries over the binary field, and the row sums "
                    + "then fix the diagonal to that of the Laplacian. Conversely, if the "
                    + "Laplacian has corank one, its kernel is spanned by the all-ones vector. "
                    + "Every proper subset of its columns is therefore independent."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-minimum-rank"),
                DeclarationHandle.Create(Owner + "binary_minimum_rank_eq"),
                H("Exact attained minimum"), StatementSource.FromAuthor(AttainedMinimum()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The formula gives the least feasible rank of every finite "
                        + "simple graph, including rank zero for the empty vertex type.")),
                    Paragraph(Text("Rank zero forces an edgeless graph and is attained by the "
                        + "zero matrix. Rank one forces every column to be the same nonzero "
                        + "column. Symmetry of the off-diagonal pattern then forces a complete "
                        + "graph, for which the all-ones matrix attains rank one when there is "
                        + "at least one vertex.")),
                    Paragraph(Text("If a binary full-spark matrix has rank at least two, each "
                        + "set of rank plus one columns has a dependence whose coefficients "
                        + "are all one. If there were at least rank plus two columns, two such "
                        + "sets differing by one column would give a dependence on two "
                        + "columns, contradicting full spark. The only remaining candidate "
                        + "ranks are therefore the vertex count minus one and the vertex "
                        + "count. The first is decided by the Laplacian. To attain full rank, "
                        + "complete the diagonal recursively so that a principal minor is "
                        + "nonsingular. The two choices for the remaining diagonal entry give "
                        + "determinants differing by that minor, so one is nonzero."))),
                DescribeRole.Theorem))));

    private static Formula Field => Call("ZMod", D(2));

    private static Formula VertexCount => Call("card", F.Id("V"));

    private static Formula CorankOneRank =>
        new Formula.Binary(VertexCount, FormulaBinaryOperator.Subtract, D(1));

    private static Formula LaplacianRank(Formula graph) => Call("rank", Call("lapMatrix", Field, graph));

    private static Formula RankFormula()
    {
        Formula g = F.Id("G"), r = CorankOneRank;
        Formula empty = Equal(g, Seq(Operatorname, Grp(F.Id("Bot"), Dot, F.Id("bot"))));
        Formula complete = Equal(g, Seq(Operatorname, Grp(F.Id("Top"), Dot, F.Id("top"))));
        Formula remaining = Call("ite", Equal(LaplacianRank(g), r), r, VertexCount);
        return Disp(WithGraph(Equal(Call("binaryMinimumRankFormula", g),
            Call("ite", empty, D(0), Call("ite", complete, D(1), remaining)))));
    }

    private static Formula CorankOne()
    {
        Formula g = F.Id("G"), r = CorankOneRank;
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, VertexCount);
        Formula feasible = new Formula.Relation(r, FormulaRelationOperator.MemberOf,
            Call("feasibleRanks", g, Field));
        Formula iff = new Formula.Logic(feasible, FormulaLogicOperator.Iff, Equal(LaplacianRank(g), r));
        return Disp(WithGraph(new Formula.Logic(positive, FormulaLogicOperator.Implies,
            Seq(Open, iff, Close))));
    }

    private static Formula AttainedMinimum()
    {
        Formula g = F.Id("G"), r = Call("binaryMinimumRankFormula", g);
        Formula equality = Equal(Call("minimumRank", g, Field), r);
        Formula attainment = Call("IsLeast", Call("feasibleRanks", g, Field), r);
        return Disp(WithGraph(new Formula.Logic(equality, FormulaLogicOperator.And, attainment)));
    }

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula WithGraph(Formula body)
    {
        Formula v = F.Id("V"), g = F.Id("G");
        return All("V", F.Id("Type"), Instance(Call("Fintype", v), All("G", Call("SimpleGraph", v),
            Instance(Call("DecidableEq", v), Instance(Call("DecidableRel", Seq(g, Dot, F.Id("Adj"))),
                body)))));
    }
}
