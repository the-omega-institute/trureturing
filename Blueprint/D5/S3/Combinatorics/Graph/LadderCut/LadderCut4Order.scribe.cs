using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class LadderCut4OrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An order on disconnected ladder four-sets and exchanges at the two blocked targets.",
        H("An order on disconnected ladder four-sets"),
        Blocks(Describe.Lean(
            DescribeId.Create("ladder-four-cut-order"),
            DeclarationHandle.Create(Module + ".fourCutOrder"),
            H("The order by minimum vertex and its neighbors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For n ≥ 5 and either seam, the order is on four-vertex subsets "
                    + "whose induced graph is disconnected. Order vertices along row a and back "
                    + "along row b. Compare each four-set first by its least vertex. Put "
                    + "the seam target last in its minimum block. For the other comparisons "
                    + "in a block, compare the number of neighbors of the minimum, the "
                    + "neighbor subset, then the tail. For a common singleton neighbor set, "
                    + "prioritize tail vertices that miss the sole neighbor.")),
                Paragraph(Text("The two blocked targets both contain the neighborhood of a₀. "
                    + "The first target adds b₁, and the seam target adds the rung mate of the "
                    + "seam neighbor of a₀. For each target, every distinct disconnected "
                    + "four-set supplies a fresh vertex other than a₀. Otherwise the "
                    + "disconnected set would itself be a replacement using a blocked "
                    + "insertion. At the seam target the repair decreases the minimum or "
                    + "removes the last position in its block. At the first target a repair "
                    + "can also decrease the neighbor count, the neighbor subset, or the "
                    + "tail comparison."))),
            DescribeRole.Definition))));
}
