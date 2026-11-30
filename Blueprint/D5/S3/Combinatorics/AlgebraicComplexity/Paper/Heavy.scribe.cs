using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class HeavyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, proof of Proposition prop:pieces: heavy nodes and pieces", H("The paper, proof of Proposition prop:pieces: heavy nodes and pieces"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Heavy.piece_lt"),
                H("piece_lt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A rooted tree by stages with two weights at every node: \"Call a node of the tree heavy if it is the root or if #(given nodes below)/(4M) + #(units below)/(2Ŷ) > 1/k ... A piece is a heavy node, or the subtree of a light node with a heavy parent.\" A node is below itself, and the units below a node are counted at their lower ends.")))))));
}
