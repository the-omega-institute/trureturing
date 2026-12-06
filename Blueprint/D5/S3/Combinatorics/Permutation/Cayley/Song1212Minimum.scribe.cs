using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212MinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the minimum",
        H("Deleting the minimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("avoids-insertmin-iff"),
                DeclarationHandle.Create(Module + ".avoids_insertMin_iff"),
                H("avoids insertMin iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("With first occupied gap a, the word formed by incrementing the old ranks and inserting minima avoids 1212 exactly when the old word avoids 1212 and the crossing profile is at most a at each occupied gap. Any occurrence using minima has two of them in the smaller positions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("primitive-insertmin-iff"),
                DeclarationHandle.Create(Module + ".primitive_insertMin_iff"),
                H("primitive insertMin iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The inserted word is a primitive avoider precisely when the reduced word avoids 1212, the occupied gaps are strictly increasing, each threshold is at most the first gap, and any equal adjacency of the reduced word lies across the first gap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("minimumequiv"),
                DeclarationHandle.Create(Module + ".minimumEquiv"),
                H("minimumEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For each positive number of minima and each exact alphabet, deletion and reinsertion identify the specified minimum-position fiber with a mask and a reduced word. The mask and order of the remaining positions recover the original word."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-insertmin"),
                DeclarationHandle.Create(Module + ".profile_insertMin"),
                H("profile insertMin"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At a cut in the inserted word take the maximum of two contributions. The old contribution is the relocated threshold at the cut obtained by counting old positions on the left. The new contribution is the last new minimum on the left if some new minimum lies on the right, and zero otherwise."))),
                DescribeRole.Theorem))));
}
