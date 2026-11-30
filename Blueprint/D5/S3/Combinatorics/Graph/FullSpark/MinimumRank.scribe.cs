using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class MinimumRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/deaett2026matroid");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained minimum rank of exact graph-pattern full-spark matrices over infinite fields.",
        H("The full-spark minimum rank"),
        Blocks(
            Definition("feasible-ranks", "Feasible ranks", "feasibleRanks",
                FeasibleRanksDefinition(),
                "The feasible ranks are realized by full-spark matrices with the given exact "
                + "off-diagonal graph pattern."),
            Definition("admissible-nullities", "Admissible nullities", "admissibleNullities",
                AdmissibleNullitiesDefinition(),
                "An admissible nullity is a natural number at most the vertex count that is "
                + "also at most every vertex degree and satisfies the disjoint-block inequalities."),
            Definition("maximum-nullity", "Largest admissible nullity", "maximumNullity",
                MaximumNullityDefinition(),
                "The largest admissible nullity exists because zero is admissible and "
                + "the candidate set is finite."),
            Definition("minimum-rank-formula", "Rank formula", "minimumRankFormula",
                MinimumRankFormulaDefinition(),
                "The formula gives zero for an edgeless graph. Otherwise it subtracts the "
                + "largest admissible nullity from the vertex count."),
            Definition("minimum-rank", "Full-spark minimum rank", "minimumRank",
                MinimumRankDefinition(),
                "The minimum rank is the infimum of the feasible ranks."),
            Describe.Lean(DescribeId.Create("minimum-rank-equality"),
                DeclarationHandle.Create(Owner + "minimum_rank_eq"), H("Exact attained minimum"),
                StatementSource.FromAuthor(AttainedMinimum()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite simple graph and every infinite field, "
                        + "the formula is a feasible rank and is at most every other feasible rank.")),
                    Paragraph(Text("In an edgeless graph the zero matrix attains rank zero. "
                        + "If there is an edge, a matching matrix has a nonzero entry and "
                        + "positive rank. The largest admissible nullity is less than the "
                        + "vertex count by the degree bound. The positive-rank criterion both "
                        + "realizes the proposed minimum and bounds the nullity of every "
                        + "feasible matrix above by the largest admissible nullity.")),
                    Paragraph(Text("If the graph has both an edge and an isolated vertex, "
                        + "the degree bound at that vertex forces the largest admissible nullity "
                        + "to be zero. The attained minimum is then the vertex count, which is "
                        + "also an upper bound on matrix rank. Every feasible matrix therefore "
                        + "has full rank."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("deaett-furst-hutchens-mitchell-full-spark-minimum-rank"),
                    ResolutionKind.Proved)))));

    private static Formula FeasibleRanksDefinition()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("K"), r = F.Id("r"), a = F.Id("A");
        Formula realization = new Formula.Logic(Call("HasGraphPattern", g, k, a),
            FormulaLogicOperator.And, new Formula.Logic(Call("IsFullSpark", k, a),
                FormulaLogicOperator.And, Equal(Call("rank", a), r)));
        Formula exists = Bind(Exists, "A", Call("Matrix", v, v, k), realization);
        Formula set = Seq(OpenBrace, r, Sp, Colon, Sp, Naturals, Sp, Mid, Sp, exists, CloseBrace);
        return Disp(WithGraphAndField(Equal(Call("feasibleRanks", g, k), set)));
    }

    private static Formula AdmissibleNullitiesDefinition()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("k");
        Formula limit = new Formula.Binary(VertexCount(v), FormulaBinaryOperator.Add, D(1));
        Formula range = QualifiedCall("Finset", "range", limit);
        Formula degreeBound = All("v", v, new Formula.Relation(k, FormulaRelationOperator.LessThanOrEqual,
            Call("degree", g, F.Id("v"))));
        Formula conditions = new Formula.Logic(Parenthesized(degreeBound), FormulaLogicOperator.And,
            Call("BlockInequalities", g, k));
        Formula predicate = Parenthesized(Seq(LambdaLower, Sp,
            Parenthesized(Seq(k, Sp, Colon, Sp, Naturals)), Sp, Mapsto, Sp, conditions));
        return Disp(WithGraph(Equal(Call("admissibleNullities", g),
            QualifiedCall("Finset", "filter", predicate, range))));
    }

    private static Formula MaximumNullityDefinition()
    {
        Formula g = F.Id("G");
        Formula sup = QualifiedCall("Finset", "sup", Call("admissibleNullities", g), F.Id("id"));
        return Disp(WithGraph(Equal(Call("maximumNullity", g), sup)));
    }

    private static Formula MinimumRankFormulaDefinition()
    {
        Formula g = F.Id("G");
        Formula edgeless = Equal(g, Qualified("Bot", "bot"));
        Formula rank = new Formula.Binary(VertexCount(F.Id("V")), FormulaBinaryOperator.Subtract,
            Call("maximumNullity", g));
        return Disp(WithGraph(Equal(Call("minimumRankFormula", g), Call("ite", edgeless, D(0), rank))));
    }

    private static Formula MinimumRankDefinition()
    {
        Formula g = F.Id("G"), k = F.Id("K");
        return Disp(WithGraphAndField(Equal(Call("minimumRank", g, k), Call("sInf", Call("feasibleRanks", g, k)))));
    }

    private static Formula AttainedMinimum()
    {
        Formula g = F.Id("G"), k = F.Id("K");
        Formula proposedRank = Call("minimumRankFormula", g);
        Formula equality = new Formula.Relation(Call("minimumRank", g, k),
            FormulaRelationOperator.Equal, proposedRank);
        Formula attainment = Call("IsLeast", Call("feasibleRanks", g, k), proposedRank);
        return Disp(WithGraph(WithInfiniteField(
            new Formula.Logic(equality, FormulaLogicOperator.And, attainment))));
    }

    private static DocumentBlock Definition(string id, string title, string declaration, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula VertexCount(Formula vertexType) => QualifiedCall("Fintype", "card", vertexType);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Qualified(string owner, string name) =>
        Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name)));

    private static Formula QualifiedCall(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Qualified(owner, name), [.. args]);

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

    private static Formula WithGraphAndField(Formula body)
    {
        Formula v = F.Id("V"), k = F.Id("K");
        return All("V", F.Id("Type"), Instance(Call("Fintype", v), All("G", Call("SimpleGraph", v),
            All("K", F.Id("Type"), Instance(Call("Field", k), body)))));
    }
}
