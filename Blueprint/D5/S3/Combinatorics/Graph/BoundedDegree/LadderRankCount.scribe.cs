using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundedDegree;

internal sealed class LadderRankCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/higuitadiazlopezroldancorrea2026ladderquestions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A binomial formula gives each static rank count with the exact boundary parity.",
        H("Binomial rank counts of open ladders"),
        Blocks(
            Describe.Lean(DescribeId.Create("rank-formula"),
                DeclarationHandle.Create(Owner + "rankFormula"), H("Gap count and orientations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let e be the number of singleton ends and m the number of full columns. "
                    + "At positive rank k at most m+e, choose m+e−k empty slots from k−1+e possible slots. "
                    + "The orientation multiplier is two with no singleton end and one with exactly one. "
                    + "With two singleton ends the multiplier is one for equal rows at odd k or distinct rows at even k, and zero otherwise. "
                    + "Ranks above m+e have count zero. At rank zero only the empty graph has a configuration."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rank-count"),
                DeclarationHandle.Create(Owner + "jammedRankCount_columns"), H("Exact binomial rank count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every width, pair of optional end rows, and rank, the binomial formula equals the number of jammed configurations. "
                    + "After an occupied column, a further occupied full column uses the opposite row, either immediately or after one empty full column. "
                    + "This splits the suffix recurrence into the two summands of Pascal's identity. "
                    + "The terminal singleton fixes the final row whether it is occupied or dominated by its neighbor. "
                    + "With no full columns, one singleton gives one configuration at rank one. Two equally placed singletons give two configurations at rank one, and two in different rows give one configuration at rank two."))),
                DescribeRole.Theorem))));
}
