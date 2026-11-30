using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class TreeNetworksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Networks are sums of thin trees\": Theorem thm:tree", H("The paper, section \"Networks are sums of thin trees\": Theorem thm:tree"),
        Blocks(
            Paragraph(Text("A network is given by numbers of units between pairs of nodes and, at every node, a table of the bits of the units at it. The moves of the tower plan rewrite its value as a sum, over good outcomes, of values of networks on trees.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/TreeNetworks.const_pow_le"),
                H("const_pow_le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Powers of a constant times Z are powers of Z.")))))));
}
