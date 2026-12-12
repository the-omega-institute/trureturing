using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.SemiBaxter;

internal sealed class SemiBaxterInsertionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beatonbritt2026poweredcatalan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the largest entry gives the parent of every nonempty 14-2-3 avoider.",
        H("Maximum insertion for 14-2-3 avoidance"),
        Blocks(
            Describe.Lean(DescribeId.Create("literal-1423"),
                DeclarationHandle.Create(Prefix + "Literal1423"),
                H("The first pair is adjacent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A word contains 14-2-3 if there are positions a, a+1, c, d in increasing order with values w[a] < w[c] < w[d] < w[a+1]."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("literal-word-iff"),
                DeclarationHandle.Create(Prefix + "literal_word_iff"),
                H("One-based words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Adding one to each value of a permutation of Fin n gives a permutation word of 1 through n. The occurrence predicate is preserved in both directions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("legal-insertion"),
                DeclarationHandle.Create(Prefix + "avoids_insertMax_iff"),
                H("Legal gaps for a new maximum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The child avoids 14-2-3 exactly when the parent avoids it and the new maximum is placed at the front or after an active entry. An entry is active when the larger entries to its right are decreasing.")),
                    Paragraph(Text("Any occurrence created by maximum deletion uses the newly adjacent pair. Inserting the deleted maximum as the larger entry of that pair witnesses an occurrence in the original permutation. The position of the maximum then determines a unique parent and gap."))),
                DescribeRole.Theorem)),
        []));
}
