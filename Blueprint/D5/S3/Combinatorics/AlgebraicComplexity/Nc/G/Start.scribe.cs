using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.G;

internal sealed class StartDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Start: units (general laws)", H("Start: units (general laws)"),
        Blocks(
            Paragraph(Text("The sum over the segments with staircase support is the sum, over the row data and the numbers of units, of the values of the starting positions.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/G/Start.start"),
                H("start"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Start.** The value of an automaton in `K * T` steps is the sum, over the states between the blocks, the row data and the numbers of units, of the values of the starting positions.")))))));
}
