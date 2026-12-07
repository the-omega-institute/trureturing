using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212ProfileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Crossing profiles",
        H("Crossing profiles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("profile"),
                DeclarationHandle.Create(Module + ".profile"),
                H("profile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At gap b, take the maximum of zero and the positive positions i at or before b with an equal letter strictly after b."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-duplicate"),
                DeclarationHandle.Create(Module + ".profile_duplicate"),
                H("profile duplicate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For any word, let t be the positive position of the letter to duplicate. Cuts before t keep their old value. The new internal cut has value t. At a cut b after both copies, take the old value at b − 1 and add one exactly when that value is at least t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("duplicate-eligible"),
                DeclarationHandle.Create(Module + ".duplicate_eligible"),
                H("duplicate eligible"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At an old cut b at or after t, the doubled profile at b + 1 is at most t exactly when the old profile at b is strictly less than t. This includes the gap immediately after the right copy and the terminal gap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("avoids-comp-iff"),
                DeclarationHandle.Create(Module + ".avoids_comp_iff"),
                H("avoids comp iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Precomposing with any monotone surjection of chains preserves avoidance of the alternating pattern. Consecutive indices in a scattered occurrence have unequal letters, so their images remain strictly increasing."))),
                DescribeRole.Theorem))));
}
