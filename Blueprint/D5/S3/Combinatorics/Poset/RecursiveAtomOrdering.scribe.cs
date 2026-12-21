using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class RecursiveAtomOrderingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/RecursiveAtomOrdering";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/wachs2006poset");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Recursive atom orderings and cover paths.", "symbolic-finite-poset-proof"),
        H("Recursive atom orderings and cover paths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("recursiveatomordering"),
                DeclarationHandle.Create(Module + ".pairwise_path_shelling"),
                H("Earlier paths can be exchanged across one vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Realize recursive atom orders as injective cover positions that depend on the entire saturated prefix. Compare saturated paths to the same endpoint lexicographically by these positions.")),
                    Paragraph(Text("For an earlier path C and a later path D, there is a path E earlier than D for which the vertices of D absent from E form a singleton. That single vertex does not belong to C. The proof follows a common initial edge recursively or uses the first common vertex after the paths diverge and the recursive atom exchange condition."))),
                DescribeRole.Theorem))));
}
