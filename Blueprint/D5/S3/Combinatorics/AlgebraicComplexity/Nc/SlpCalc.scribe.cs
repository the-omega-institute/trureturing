using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class SlpCalcDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A calculus for straight-line programs", H("A calculus for straight-line programs"),
        Blocks(
            Paragraph(Text("Functions with values in `ℕ` (below `D`); `Cost D A c h` means that `h` is computed in at most `c` steps from functions of the set `A`.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/SlpCalc.ite"),
                H("ite"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A choice.")))))));
}
