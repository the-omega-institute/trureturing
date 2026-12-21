using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramShelling;

internal sealed class RemainderOneCoversDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Covers in the remainder-one ordered-partition poset.", "symbolic-finite-poset-proof"),
        H("Covers in the remainder-one ordered-partition poset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("remainder-one-covers"),
                DeclarationHandle.Create(Module + ".covBy_iff_merge"),
                H("Covers are single legal runs of merges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The native order is adjacent coarsening of ordered partitions of Fin n. Each block has cardinality congruent to one modulo the positive integer d.")),
                    Paragraph(Text("In a common coarsening each resulting block comes from a consecutive fiber. Since the original blocks all have size one modulo d, the coarse block does too exactly when its fiber has size one modulo d.")),
                    Paragraph(Text("A cover merges d + 1 consecutive blocks into one. Every strict coarsening merges some fiber of at least that size, so one legal run can be merged before reaching the prescribed coarsening. Such a merge deletes exactly d cumulative cuts, and distinct starting indices delete different sets of cuts. The starting index of each cover is unique."))),
                DescribeRole.Theorem))));
}
