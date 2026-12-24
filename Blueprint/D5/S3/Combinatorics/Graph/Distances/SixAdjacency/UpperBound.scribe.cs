using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class UpperBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Repairing six-adjacency generators.",
        H("Repairing six-adjacency generators"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-generator-extension"),
                DeclarationHandle.Create(Owner + "repair_six_extension"),
                H("Repair with a pair budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a six-adjacency generator of a finite simple graph H with feasible join. Its lift "
                    + "with the apex extends to a join generator of size at most |S| + 1 + ⌊binom(|S|,2)/6⌋ + 5(1 + "
                    + "2|S|). Two four-element outside sets of vertices outside S share at most one point, so each "
                    + "occupies six distinct pairs. Adding each such vertex repairs its deficiency. The remaining "
                    + "deficient vertices require at most five additions each."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-adjacency-dimension-upper"),
                DeclarationHandle.Create(Owner + "adim_join_six_size"),
                H("Bound on the attained join dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under join feasibility both dimensions are attained. If the base dimension is t, the join "
                    + "dimension is at most t + 1 + ⌊binom(t,2)/6⌋ + 5(1 + 2t). Apply the extension bound to a "
                    + "minimum base generator."))),
                DescribeRole.Theorem)),
        []));
}
