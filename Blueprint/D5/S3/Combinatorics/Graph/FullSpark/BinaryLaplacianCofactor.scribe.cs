using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class BinaryLaplacianCofactorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank preservation under zero-sum deletion and the attained binary full-spark rank formula from a principal cofactor.",
        H("The binary Laplacian cofactor formula"),
        Blocks(
            Describe.Lean(DescribeId.Create("zero-sum-rank-deletion"),
                DeclarationHandle.Create(Owner + "rank_delete_row_column_of_sum_eq_zero"),
                H("Rank preservation after deleting a row and a column"),
                StatementSource.FromAuthor(RankDeletion()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a rectangular matrix over a field, with finite row and "
                        + "column types. If every row sum and every column sum is zero, delete "
                        + "any one row and any one column. The rank is preserved, even when a "
                        + "retained index type is empty. Here deleteRowColumn restricts the "
                        + "matrix to the two subtypes that exclude the chosen indices.")),
                    Paragraph(Text("The deleted column is the negative sum of the retained "
                        + "columns. Multiplication by the matrix with these reconstruction "
                        + "coefficients recovers the original matrix. The product has rank "
                        + "at most that of the retained columns, and submatrix restriction gives "
                        + "the reverse inequality. Column sums still vanish after the column "
                        + "deletion, so transposition lets the same argument recover the row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-laplacian-corank"),
                DeclarationHandle.Create(Owner + "binary_laplacian_cofactor_ne_zero_iff"),
                H("A principal cofactor detects corank one"),
                StatementSource.FromAuthor(CorankCriterion()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Mathlib's Laplacian annihilates the all-ones vector, "
                    + "and symmetry gives zero column sums. Deleting the row and column at any "
                    + "vertex therefore preserves rank. The resulting square matrix has order "
                    + "one less than the vertex count, and its determinant is nonzero exactly "
                    + "when it has full rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attained-binary-minimum"),
                DeclarationHandle.Create(Owner + "binary_minimum_rank_cofactor"),
                H("Exact attained minimum from one cofactor"),
                StatementSource.FromAuthor(AttainedMinimum()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("An edgeless graph has minimum rank zero. Every other "
                        + "complete graph has minimum rank one. For the remaining graphs, "
                        + "delete the row and column at any vertex and take the determinant "
                        + "over the binary field. Determinant one gives the vertex count minus "
                        + "one, and determinant zero gives the vertex count.")),
                    Paragraph(Text("The sole nonzero element of the binary field is one. "
                        + "The cofactor criterion thus translates the Laplacian-rank test in "
                        + "the attained binary minimum-rank theorem. Each resulting rank is "
                        + "both feasible and least among feasible ranks."))),
                DescribeRole.Theorem))));

    private static Formula RankDeletion()
    {
        Formula k = F.Id("K"), r = F.Id("R"), c = F.Id("C"), a = F.Id("A");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula rows = Seq(Open, All("i", r, Equal(Call("rowSum", a, i), D(0))), Close);
        Formula columns = Seq(Open, All("j", c, Equal(Call("columnSum", a, j), D(0))), Close);
        Formula result = Equal(
            Call("rank", Call("deleteRowColumn", a, F.Id("r"), F.Id("c"))), Call("rank", a));
        Formula conclusion = Logic(rows, FormulaLogicOperator.Implies,
            Logic(columns, FormulaLogicOperator.Implies, result));
        Formula inputs = All("A", Call("Matrix", r, c, k), All("r", r, All("c", c, conclusion)));
        Formula instances = Instance(Call("Field", k), Instance(Call("Fintype", r),
            Instance(Call("Fintype", c), Instance(Call("DecidableEq", c), inputs))));
        return Disp(All("K", F.Id("Type"), All("R", F.Id("Type"), All("C", F.Id("Type"), instances))));
    }

    private static Formula BinaryField => Call("ZMod", D(2));

    private static Formula Laplacian => Call("lapMatrix", BinaryField, F.Id("G"));

    private static Formula Cofactor =>
        Call("det", Call("deleteRowColumn", Laplacian, F.Id("v"), F.Id("v")));

    private static Formula VertexCount => Call("card", F.Id("V"));

    private static Formula CorankOne =>
        new Formula.Binary(VertexCount, FormulaBinaryOperator.Subtract, D(1));

    private static Formula CorankCriterion() =>
        Disp(WithVertex(Logic(new Formula.Relation(Cofactor, FormulaRelationOperator.NotEqual, D(0)),
            FormulaLogicOperator.Iff, Equal(Call("rank", Laplacian), CorankOne))));

    private static Formula AttainedMinimum()
    {
        Formula g = F.Id("G");
        Formula edgeless = Equal(g, Seq(Operatorname, Grp(F.Id("Bot"), Dot, F.Id("bot"))));
        Formula complete = Equal(g, Seq(Operatorname, Grp(F.Id("Top"), Dot, F.Id("top"))));
        Formula rank = Call("ite", edgeless, D(0), Call("ite", complete, D(1),
            Call("ite", Equal(Cofactor, D(1)), CorankOne, VertexCount)));
        return Disp(WithVertex(Logic(Equal(Call("minimumRank", g, BinaryField), rank),
            FormulaLogicOperator.And, Call("IsLeast", Call("feasibleRanks", g, BinaryField), rank))));
    }

    private static Formula WithVertex(Formula body)
    {
        Formula v = F.Id("V");
        return All("V", F.Id("Type"), Instance(Call("Fintype", v),
            Instance(Call("DecidableEq", v), All("G", Call("SimpleGraph", v),
                Instance(Call("DecidableRel", Seq(F.Id("G"), Dot, F.Id("Adj"))),
                    All("v", v, body))))));
    }

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
}
