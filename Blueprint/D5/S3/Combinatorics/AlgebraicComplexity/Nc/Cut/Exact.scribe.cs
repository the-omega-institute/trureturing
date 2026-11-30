using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut;

internal sealed class ExactDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exactness of a whole cut", H("Exactness of a whole cut"),
        Blocks(
            Paragraph(Text("The value of an automaton is the sum, over the states between the blocks, the row data, the numbers of units, the outcomes of the moves, and the contents of the units shared by different groups, of the products of the values of the groups.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Exact.groupVal_ne_none"),
                H("groupVal_ne_none"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("If the tables vanish unless all units held are present, the contents of shared units are present.")))))));
}
