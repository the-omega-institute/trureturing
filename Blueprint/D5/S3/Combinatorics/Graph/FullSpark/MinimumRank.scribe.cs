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
                "The feasible ranks are realized by full-spark matrices with the given exact "
                + "off-diagonal graph pattern."),
            Definition("admissible-nullities", "Admissible nullities", "admissibleNullities",
                "An admissible nullity is a natural number at most the vertex count that is "
                + "also at most every vertex degree and satisfies the disjoint-block inequalities."),
            Definition("maximum-nullity", "Largest admissible nullity", "maximumNullity",
                "The largest admissible nullity exists because zero is admissible and "
                + "the candidate set is finite."),
            Definition("minimum-rank-formula", "Rank formula", "minimumRankFormula",
                "The formula gives zero for an edgeless graph. Otherwise it subtracts the "
                + "largest admissible nullity from the vertex count."),
            Definition("minimum-rank", "Full-spark minimum rank", "minimumRank",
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
                DescribeRole.Theorem))));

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

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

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
}
