using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut;

internal sealed class BlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Blocks of a run", H("Blocks of a run"),
        Blocks(
            Paragraph(Text("A run of `K * T` steps is cut into `K` blocks of `T` steps. The value of the automaton is a sum, over the states between the blocks, over the ways to cut the inputs, and over the common segments `X s α β` written on tape `s` by block `α` and read by block `β` (staircase support), of the product of the weights of the blocks.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Blocks.runVal_blocks"),
                H("runVal_blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The value as a sum over states and over what the blocks emit.")))))));
}
