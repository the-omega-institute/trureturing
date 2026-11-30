using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tape;

internal sealed class RunDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Runs of automata", H("Runs of automata"),
        Blocks(
            Paragraph(Text("A letter of a run is `none` (idle) or a letter on a channel. The value of an automaton at an input is the sum, over all runs of length `t` that put the same word on both sides of every tape and the input on the input channels, of their weights.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run.runVal"),
                H("runVal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The value of an automaton with transition matrices `mu`, initial state `i` and final state `e` at the input `u`: the sum over the matched runs of length `t`."))), DescribeRole.Definition))));
}
