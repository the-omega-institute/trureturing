using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class GraphBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The labeled suppression data transports the row optimization to all finite connected simple graphs with minimum degree at least two and edge count n+2.",
        H("Actual graph upper bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("order-ge-four"),
                DeclarationHandle.Create(Prefix + "order_ge_four"), H("Minimum possible order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The simple graph edge-count bound forces n≥4 when m=n+2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-large-optimum"),
                DeclarationHandle.Create(Prefix + "dartKemeny_large_optimum"), H("Large-order graph bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For n≥10 the sharp bound holds, with equality exactly when the actual normalized core is the hub with unit bridges and balanced cycle lengths."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-small-optimum"),
                DeclarationHandle.Create(Prefix + "dartKemeny_small_optimum"), H("Small-order graph bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For orders 4 through 9 equality holds exactly for an actual normalized labeling with the row and length tuple from the certified table."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-optimum"),
                DeclarationHandle.Create(Prefix + "dartKemeny_optimum"), H("All admissible orders"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two order ranges combine into one sharp upper bound and equivalent condition on the actual normalized suppressed core."))), DescribeRole.Theorem))));
}
