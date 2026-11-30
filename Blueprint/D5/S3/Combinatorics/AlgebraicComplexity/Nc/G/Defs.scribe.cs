using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.G;

internal sealed class DefsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cut from general exchange identities: definitions", H("The cut from general exchange identities: definitions"),
        Blocks(
            Paragraph(Text("A law has roles, slots (one bit per block, seen by the two roles at the ends of the slot), channels (strings shared by two roles) and an index: the product of the equalities of the two copies of the bit of every slot is a sum, over indices and strings, of products of tables of the roles. A move has a law and a party for every role. In a move `t` units are given at every slot (missing units are replaced by zeros), and the strings on a channel (a label and the string of the law for every block) are cut into new units.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/G/Defs.grpVal"),
                H("grpVal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The value of a group."))), DescribeRole.Definition))));
}
