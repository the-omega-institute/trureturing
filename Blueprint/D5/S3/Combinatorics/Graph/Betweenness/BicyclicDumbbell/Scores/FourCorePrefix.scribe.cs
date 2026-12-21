using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores;

internal sealed class FourCorePrefixDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first six hundred keys in the ordered four-core list satisfy the strict native score inequality.",
        H("Strict score certificates for the four-core representatives"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scores/MostafaK4ExportAxis.exportedKeys4_perm_packedInputKeys4"),
                H("Ordered four-core key axis"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The explicit ordered list of 1815 keys is a permutation of the packed representative keys used in the coverage theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Scores/FourCorePrefix.prefix_strict"),
                H("Strict initial interval"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The first six hundred keys are partitioned into consecutive batches of five. Each batch checks the native strict inequality using its compact geodesic certificate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Scores/FourCorePrefix.packed_scores4_of_tail"),
                H("Sufficiency of the remaining keys"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Strict inequalities for the connected decodings of the remaining 1215 keys, together with the initial interval, yield the strict inequalities for the full packed representative list."))),
                DescribeRole.Theorem))));
}
