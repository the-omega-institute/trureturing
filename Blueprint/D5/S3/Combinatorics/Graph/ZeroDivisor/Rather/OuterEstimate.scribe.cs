using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor.Rather;

internal sealed class OuterEstimateDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponent gaps and weights bound the remainder at |y| ≥ 2.",
        H("Nonvanishing from exponent gaps"),
        Blocks(Describe.Lean(
            DescribeId.Create("outerestimate"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterEstimate.outer_nonzero_of_sparse_gaps"),
            H("Nonvanishing from exponent gaps"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Exponent gaps and weights bound the remainder at |y| ≥ 2.")),
                Paragraph(Text("Normalize by a maximal power. The positive tail has even gaps and fibers of size at most two. The negative tail uses distinct layer offsets. The clique terms are bounded by their total weight and their gap below the maximum."))),
            DescribeRole.Theorem))));
}
