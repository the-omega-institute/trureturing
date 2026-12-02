using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class PatternRealizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.";
    private static readonly LibraryNoteRef Mds = LibraryNoteRef.Create("D5/L/Algebra/lovett2018mds");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive-rank full-spark graph-pattern feasibility over an infinite field.",
        H("Full-spark matrix realization"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph-pattern"), DeclarationHandle.Create(Owner + "HasGraphPattern"),
                H("Exact graph pattern"), StatementSource.FromAuthor(GraphPatternDefinition()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An off-diagonal matrix entry is nonzero exactly when its two "
                    + "indices are adjacent. The diagonal is free."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("full-spark"), DeclarationHandle.Create(Owner + "IsFullSpark"),
                H("Full spark"), StatementSource.FromAuthor(FullSparkDefinition()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every set of columns of size equal to the matrix rank is "
                    + "linearly independent over the scalar field."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-full-spark-iff"),
                DeclarationHandle.Create(Owner + "exists_full_spark_iff"),
                H("Feasible positive ranks"),
                StatementSource.FromAuthor(PositiveRankCriterion()),
                AssessedProvenance.FromRepo(Mds),
                Blocks(
                    Paragraph(Text("Let G be a finite simple graph of order n and K an infinite "
                        + "field. For a positive integer r at most n, put k equal to n−r. An "
                        + "exact graph-pattern full-spark matrix of rank r exists exactly when "
                        + "each vertex has degree at least k and all disjoint-block inequalities hold.")),
                    Paragraph(Text("For necessity, restriction of the row space onto any at most "
                        + "r columns is surjective. An independent family of selected rows "
                        + "vanishes simultaneously off its closed neighborhood. Rank–nullity "
                        + "applied to projection onto these common zero coordinates, or to an "
                        + "r-element subset of them, gives the required neighborhood surplus. "
                        + "Every row is nonzero because full spark makes every column nonzero "
                        + "and the off-diagonal support is symmetric. Applying the same bound "
                        + "to every individual row gives the global degree condition.")),
                    Paragraph(Text("For sufficiency, the block criterion gives r admissible "
                        + "rows. In any r-column restriction, Hall's theorem matches all rows "
                        + "to permitted columns. Specializing the corresponding independent "
                        + "entry variables to a permutation matrix proves that the symbolic "
                        + "minor is nonzero. The product of all these minors and the permitted "
                        + "entry variables has a nonzero evaluation over the infinite field.")),
                    Paragraph(Text("Each other row has at most r−1 forbidden coordinates. "
                        + "For each permitted coordinate there is a row-space vector zero on "
                        + "the forbidden coordinates and equal to one at that coordinate, by "
                        + "surjectivity onto a set of r columns. Avoiding finitely many proper "
                        + "coordinate kernels makes every permitted entry nonzero at once. "
                        + "Keep the selected rows and extend by these new rows in their span."))),
                DescribeRole.Theorem))));

    private static Formula GraphPatternDefinition()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("K"), a = F.Id("A");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula offDiagonal = new Formula.Relation(i, FormulaRelationOperator.NotEqual, j);
        Formula nonzero = new Formula.Relation(new Formula.Apply(a, [i, j]),
            FormulaRelationOperator.NotEqual, D(0));
        Formula support = new Formula.Logic(nonzero, FormulaLogicOperator.Iff, Call("Adj", g, i, j));
        Formula body = All("i", v, All("j", v,
            new Formula.Logic(offDiagonal, FormulaLogicOperator.Implies, Parenthesized(support))));
        Formula definition = new Formula.Logic(Call("HasGraphPattern", g, k, a),
            FormulaLogicOperator.Iff, Parenthesized(body));
        return Disp(All("V", F.Id("Type"), All("G", Call("SimpleGraph", v),
            WithField(All("A", Call("Matrix", v, v, k), definition)))));
    }

    private static Formula FullSparkDefinition()
    {
        Formula v = F.Id("V"), k = F.Id("K"), a = F.Id("A"), c = F.Id("C"), j = F.Id("j");
        Formula fullSize = new Formula.Relation(QualifiedCall("Finset", "card", c),
            FormulaRelationOperator.Equal, Call("rank", a));
        Formula column = QualifiedCall("Matrix", "col", a, Call("val", j));
        Formula family = Parenthesized(Seq(LambdaLower, Sp,
            Parenthesized(Seq(j, Sp, Colon, Sp, c)), Sp, Mapsto, Sp, column));
        Formula body = All("C", Call("Finset", v), new Formula.Logic(fullSize,
            FormulaLogicOperator.Implies, Call("LinearIndependent", k, family)));
        Formula definition = new Formula.Logic(Call("IsFullSpark", k, a),
            FormulaLogicOperator.Iff, Parenthesized(body));
        return Disp(All("V", F.Id("Type"), Instance(Call("Fintype", v),
            WithField(All("A", Call("Matrix", v, v, k), definition)))));
    }

    private static Formula PositiveRankCriterion()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("K"), r = F.Id("r"), a = F.Id("A");
        Formula vertexCount = QualifiedCall("Fintype", "card", v);
        Formula nullity = new Formula.Binary(vertexCount, FormulaBinaryOperator.Subtract, r);
        Formula rankBounds = new Formula.Logic(
            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, r),
            FormulaLogicOperator.And,
            new Formula.Relation(r, FormulaRelationOperator.LessThanOrEqual, vertexCount));
        Formula degreeBound = All("v", v,
            new Formula.Relation(nullity, FormulaRelationOperator.LessThanOrEqual,
                Call("degree", g, F.Id("v"))));
        Formula conditions = new Formula.Logic(Parenthesized(degreeBound), FormulaLogicOperator.And,
            Call("BlockInequalities", g, nullity));
        Formula rank = new Formula.Relation(Call("rank", a), FormulaRelationOperator.Equal, r);
        Formula matrix = new Formula.Logic(Call("HasGraphPattern", g, k, a), FormulaLogicOperator.And,
            new Formula.Logic(Call("IsFullSpark", k, a), FormulaLogicOperator.And, rank));
        Formula exists = Bind(Exists, "A", Call("Matrix", v, v, k), matrix);
        Formula criterion = new Formula.Logic(Parenthesized(exists), FormulaLogicOperator.Iff, conditions);
        return Disp(WithGraph(WithInfiniteField(All("r", Naturals,
            new Formula.Logic(rankBounds, FormulaLogicOperator.Implies, criterion)))));
    }
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula QualifiedCall(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name))), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(Forall, name, domain, body);

    private static Formula Bind(Formula quantifier, string name, Formula domain, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(F.Id(name), Sp, Colon, Sp, domain)), Comma, Sp, body);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula WithGraph(Formula body)
    {
        Formula v = F.Id("V"), g = F.Id("G");
        return All("V", F.Id("Type"), Instance(Call("Fintype", v), Instance(Call("DecidableEq", v),
            All("G", Call("SimpleGraph", v), Instance(Call("DecidableRel", Seq(g, Dot, F.Id("Adj"))), body)))));
    }

    private static Formula WithInfiniteField(Formula body)
    {
        Formula k = F.Id("K");
        return All("K", F.Id("Type"), Instance(Call("Field", k), Instance(Call("Infinite", k), body)));
    }

    private static Formula WithField(Formula body) =>
        All("K", F.Id("Type"), Instance(Call("Field", F.Id("K")), body));
}
