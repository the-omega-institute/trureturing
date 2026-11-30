using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Acc;

internal sealed class LoopDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The program that guesses a parse tree", H("The program that guesses a parse tree"),
        Blocks(
            Paragraph(Text("The argument of the loop is (the loop, (budget, (stack of gates, tree of pairs of letters))).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Acc/Loop.loopF_kv"),
                H("loopF_kv"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**The loop computes the sum over the parse trees.**")))))));
}
