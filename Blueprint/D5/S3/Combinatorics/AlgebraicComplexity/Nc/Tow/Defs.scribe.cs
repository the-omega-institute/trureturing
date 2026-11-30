using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tow;

internal sealed class DefsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Towers, routes: interface", H("Towers, routes: interface"),
        Blocks(
            Paragraph(Text("A tower: levels of chambers `X j`, typed edges `Ed j`, vertices `V j i` of type `i` (all with the local structure `Fl`, `Nr`), coverings `X j → X (j + 1)` of degree `D`, and hosts.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tow/Defs.Routes"),
                H("Routes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Routes: a walk from every chamber of `X 0` to every other one, at most `m` steps, in which every edge is used at most `Uu` times in all."))), DescribeRole.Definition))));
}
