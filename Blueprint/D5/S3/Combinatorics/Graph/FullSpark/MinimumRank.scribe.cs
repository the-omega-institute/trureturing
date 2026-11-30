using static StrataLint.Scribe.DefinitionDsl;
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
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("minimumRank"), F.Open, F.Id("G"), F.Comma, F.Id("K"), F.Close,
                    F.Sp, F.Eq, F.Sp, F.Id("minimumRankFormula"), F.Open, F.Id("G"), F.Close,
                    F.Sp, F.Land, F.Sp, F.Id("IsLeast"), F.Open, F.Id("feasibleRanks"),
                    F.Open, F.Id("G"), F.Comma, F.Id("K"), F.Close, F.Comma,
                    F.Id("minimumRankFormula"), F.Open, F.Id("G"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite simple graph and every infinite field, "
                        + "the formula is a feasible rank and is at most every other feasible rank.")),
                    Paragraph(Text("In an edgeless graph the zero matrix attains rank zero. "
                        + "If there is an edge, a matching matrix has a nonzero entry and "
                        + "positive rank. The largest admissible nullity is less than the "
                        + "vertex count by the degree bound. The positive-rank criterion both "
                        + "realizes the proposed minimum and bounds the nullity of every "
                        + "feasible matrix above by the largest admissible nullity."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("deaett-furst-hutchens-mitchell-full-spark-minimum-rank"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("isolated-vertex"),
                DeclarationHandle.Create(Owner + "feasible_ranks_eq_singleton_of_isolated"),
                H("Graphs with an edge and an isolated vertex"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("feasibleRanks"),
                    F.Open, F.Id("G"), F.Comma, F.Id("K"), F.Close, F.Sp, F.Eq, F.Sp,
                    F.OpenBrace, F.Id("n"), F.CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a finite simple graph of order n has both an edge "
                    + "and an isolated vertex, the only feasible rank over an infinite field "
                    + "is n. The isolated vertex forces the largest admissible nullity to zero, "
                    + "and no matrix rank exceeds the vertex count."))), DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
