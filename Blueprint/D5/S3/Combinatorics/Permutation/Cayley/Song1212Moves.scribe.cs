using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212MovesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two primitive moves",
        H("The two primitive moves"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gapmove"),
                DeclarationHandle.Create(Module + ".GapMove"),
                H("GapMove"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Choose one first gap and finitely many distinct later gaps whose crossing thresholds are at most the first gap. The strictly increasing gap list encodes the selected set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("splitmove"),
                DeclarationHandle.Create(Module + ".SplitMove"),
                H("SplitMove"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Choose a positive position t and duplicate its letter. The first new minimum occupies the gap between the two copies. Further chosen gaps b are original gaps at or after t with threshold strictly below t. The gap corresponding to b = t lies immediately after the right copy."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reducedemptyequiv"),
                DeclarationHandle.Create(Module + ".reducedEmptyEquiv"),
                H("reducedEmptyEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("An empty reduced chain has only the gap branch. Its only possible occupied gap is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reducedcasesequiv"),
                DeclarationHandle.Create(Module + ".reducedCasesEquiv"),
                H("reducedCasesEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("A reduced word either has unequal neighbors or has a single flat at the first occupied gap. In the second case keep the left copy and collapse the right one. Duplicating that position and restoring the mask inverts the collapse."))),
                DescribeRole.Definition))));
}
