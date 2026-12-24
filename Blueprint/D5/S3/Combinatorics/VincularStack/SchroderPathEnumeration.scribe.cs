using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class SchroderPathEnumerationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/bandlow2002schroder");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schroeder paths admit a generating tree and a count by diagonal positions.",
        H("Schroeder Paths and Diagonal Steps"),
        Blocks(
            Node("schroeder-path-labelled-level", "The labelled tree", "paths_level",
                "There is a label-preserving bijection from paths of size n to level n of the tree. The label "
                + "is two plus the length of the initial run of steps other than down. One child prepends "
                + "a diagonal. Each other child prepends an up step and inserts a down step after a chosen "
                + "prefix of that run, including the empty prefix and the full run. If there is no old "
                + "down step, the full run is the whole path. The empty path has a diagonal child and an "
                + "up-down child. Removing the first step and, for an up step, the first down recovers the parent.",
                AssessedProvenance.FromRepo(Source)),
            Node("schroeder-path-binomial-count", "Count by diagonal positions", "path_count_binomial",
                "A path of size n with k up steps is determined by a Dyck word of semilength k and a choice "
                + "of 2k positions among n plus k total steps. The other positions are diagonal. Summing "
                + "the product of the binomial coefficient and Catalan number gives the cardinality. "
                + "Bandlow, Egge and Killpatrick use this count in Section 2.",
                AssessedProvenance.FromLiterature(Source))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
