using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101BlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum deletion for bounded-block Cayley words",
        H("Minimum deletion for bounded-block Cayley words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("removeminimum"),
                DeclarationHandle.Create(Module + ".removeMinimum"),
                H("The bounded minimum-block fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Remove a minimum block of size s and retain its position set. The remaining word uses one fewer rank and retains every surviving block size. The inverse builds a word by inserting the new minimum at the marked positions and adding one to every surviving rank. This works for each positive s within a uniform block bound b."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("card-boundedword-succ"),
                DeclarationHandle.Create(Module + ".card_boundedWord_succ"),
                H("Exact-grade cardinality of bounded words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Group the minimum-deletion equivalences by their positive size s. The discarded marks contribute binomial(n, s) and all remaining ranks are counted at length n − s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rankavoidercount-1111-succ"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_1111_succ"),
                H("Exact-grade recurrence for 1111"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Use the bound three and identify bounded words with native 1111 avoiders. Each summand adds one new block of size one, two or three. At grade zero only the empty word contributes."))),
                DescribeRole.Theorem))));
}
