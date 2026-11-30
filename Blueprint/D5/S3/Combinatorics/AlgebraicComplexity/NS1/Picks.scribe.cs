using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.NS1;

internal sealed class PicksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sums over executions as sums over choices", H("Sums over executions as sums over choices"),
        Blocks(
            Paragraph(Text("A family of steps; step `i` chooses `a` from a list and writes the names that belong to `i`.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/NS1/Picks.execAll_checks_neg"),
                H("execAll_checks_neg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Checks that are not passed.")))))));
}
