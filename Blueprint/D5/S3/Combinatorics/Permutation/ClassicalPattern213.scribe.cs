using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class ClassicalPattern213Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/ClassicalPattern213.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create(
        "D5/L/PermutationPatterns/baril2020tworestrictedstacks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classical 213 containment for natural-valued words.",
        H("Classical 213 Containment"),
        Blocks(
            Describe.Lean(DescribeId.Create("classical-pattern-213"), DeclarationHandle.Create(Prefix + "Has213"),
                H("An occurrence of 213"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Three entries in their original order form an occurrence when the middle "
                    + "entry is the smallest and the last is the largest."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("classical-pattern-213-sublist"),
                DeclarationHandle.Create(Prefix + "has213_mono"),
                H("Containment survives sublist inclusion"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The three positions in a sublist give three positions in the original "
                    + "list, with the same strict inequalities."))), DescribeRole.Theorem)),
        []));
}
