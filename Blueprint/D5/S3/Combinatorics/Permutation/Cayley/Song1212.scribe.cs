using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Song's Problem 10.3",
        H("Song's Problem 10.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Module + ".result"),
                H("result"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For every finite chain and exact positive alphabet, deleting the minimum gives a natural equivalence from primitive avoiders to shorter primitive or empty avoiders with a gap move or one split. For a derivative chain with a new first position, contraction and positive run expansion give a second natural equivalence. The primitive derivative uses the induced order on the selected ordinary run starts. The complementary labels carry the unique set structure. The general count in degree zero is one."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-cayley-problem-10-3"), ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("decomposeon"),
                DeclarationHandle.Create(Module + ".decomposeOn"),
                H("decomposeOn"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The two inverse minimum moves use the increasing enumeration of the chain. Each mask determines the old labels, and a split deletes the right copy from those labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("derivativeon"),
                DeclarationHandle.Create(Module + ".derivativeOn"),
                H("derivativeOn"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Run starts exclude the newly adjoined first label. The primitive word is recovered on the chosen labels with the first label adjoined, and the complementary labels fill positive runs."))),
                DescribeRole.Definition))));
}
