using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class SchroderPathEnumerationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Words/zhao2024vincular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schroeder paths admit a generating tree and a count by diagonal positions.",
        H("Schroeder Paths and Diagonal Steps"),
        Blocks(
            Node("schroeder-path-labelled-level", "The labelled tree", "paths_level",
                "Paths of size n correspond to level n of the labelled tree. Each path has label two "
                + "plus the number of steps before its first down step. Prepend a diagonal step, or prepend "
                + "an up step and insert a down step before the first old down step. Removing the first "
                + "step and, for an up step, the first down step recovers the parent."),
            Node("schroeder-path-binomial-count", "Count by diagonal positions", "path_count_binomial",
                "A path of size n with k up steps is determined by a Dyck word of semilength k and a choice "
                + "of 2k positions among n plus k total steps. The other positions are diagonal. Summing "
                + "the product of the binomial coefficient and Catalan number gives the cardinality.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
