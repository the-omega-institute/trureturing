using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut;

internal sealed class DefsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cut: definitions", H("The cut: definitions"),
        Blocks(
            Paragraph(Text("An automaton (`mu`, `i`, `e`) with tapes `S` and one input, `K` blocks of `T` steps. Parties: the blocks (`Fin.castAdd K κ`) and `K` input parties (`Fin.natAdd K κ`), which hold the parts of the input, `ℓ` letters each. The input is treated as one more tape (`none`), written by the input parties and read by the blocks. All segments written by party `a` and read by party `b` are put into one string, which is cut into units.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Defs.sideString"),
                H("sideString"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The string on a side: for every block the label and the string of the law."))), DescribeRole.Definition))));
}
