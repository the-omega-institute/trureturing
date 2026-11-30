using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class GroupThmDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The program GROUP: the theorem", H("The program GROUP: the theorem"),
        Blocks(
            Paragraph(Text("For a fixed automaton and a fixed list of roles of laws there is one formula GROUP. Its plain sum at the script of a group is the value of the group; accepting runs exist only if the numbers of units are bounded.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/GroupThm.exists_group"),
                H("exists_group"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**GROUP.**")))))));
}
