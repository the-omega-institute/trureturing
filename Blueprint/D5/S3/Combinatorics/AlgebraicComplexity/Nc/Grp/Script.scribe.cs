using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class ScriptDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scripts", H("Scripts"),
        Blocks(
            Paragraph(Text("The script of a group is a list of instructions for the program GROUP. Keys are bit lists (paths in a trie); contents of units are lists of `ub` bits. All bit lists are `ofBits`, all small numbers `num`, all lists `listT`.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/Script.script"),
                H("script"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**The script of a group.**"))), DescribeRole.Definition))));
}
