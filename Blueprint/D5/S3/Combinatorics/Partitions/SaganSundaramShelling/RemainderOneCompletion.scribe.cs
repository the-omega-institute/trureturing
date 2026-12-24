using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramShelling;

internal sealed class RemainderOneCompletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Local semimodularity after adding a top.", "symbolic-finite-poset-proof"),
        H("Local semimodularity after adding a top"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("remainder-one-completion"),
                DeclarationHandle.Create(Module + ".local_semimodular_withTop"),
                H("Two covers have a common cover below their common upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a native common upper bound, overlapping runs can be extended within their coarse block until both covers reach the same partition. Disjoint runs can be merged independently.")),
                    Paragraph(Text("With an adjoined greatest element, the same construction applies when the two runs fit in a native common coarsening. If overlapping runs cannot be extended far enough, both children are maximal among native partitions and the new top covers them."))),
                DescribeRole.Theorem))));
}
