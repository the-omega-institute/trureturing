using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramShelling;

internal sealed class RemainderOneAtomsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Lexicographic exchange for the singleton atoms.", "symbolic-finite-poset-proof"),
        H("Lexicographic exchange for the singleton atoms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("remainder-one-atoms"),
                DeclarationHandle.Create(Module + ".r2_partition"),
                H("An adjacent descent supplies an earlier atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive ground size, the atoms above the new bottom are the orders of the singleton blocks, indexed by permutations.")),
                    Paragraph(Text("Two distinct permutations below a common coarsening differ within one of its blocks. If the first permutation is lexicographically earlier, the second has an adjacent descent within a common block. Swap this descent and merge a run of d + 1 blocks that contains it. The resulting cover of the second atom lies below the common coarsening and above an earlier atom.")),
                    Paragraph(Text("For an artificial top the same swap works when a legal run exists. When no legal run exists the artificial top covers both singleton atoms directly."))),
                DescribeRole.Theorem))));
}
