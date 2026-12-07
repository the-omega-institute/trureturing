using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class OrderThreeCharacterSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint characters of commuting cubic actions",
        H("Joint characters of commuting cubic actions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("split-diagonal-character"),
                DeclarationHandle.Create("D5/S3/Algebra/OrderThreeCharacterSplit.split_diagonal_character"),
                H("Split the nontrivial diagonal character"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let w satisfy w² + w + 1 = 0 over a field of characteristic two. A vector on which the product of two commuting cubic actions acts by w decomposes into the joint characters (1,w), (w,1), and (w²,w²).")),
                    Paragraph(Text("The three components are explicit weighted sums of the vector and its two images under the first action. Their characters for the second action follow from the diagonal eigenvalue.")),
                    Paragraph(Text("For two coordinate triples in the nine-cube, this decomposition separates the two sectors with one nontrivial character from the sector where both characters are w². Recording whether each triple has weight one or two in the latter sector gives two shape coordinates alongside the three unpermuted coordinates."))),
                DescribeRole.Theorem)
        ), []));
}
