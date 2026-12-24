using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class FiniteGroupEmbeddingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The generator bound for finite groups represented in products of complex units.",
        H("Finite group embeddings by complex characters"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("embedding-of-rank-bound"), DeclarationHandle.Create(Owner + "exists_embedding_of_rank_le"),
                H("A faithful family of complex characters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex character group has the same rank as the finite abelian source. Choose generators of the character group and evaluate them to separate the source elements, filling any unused coordinates with trivial characters."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rank-bound-of-embedding"), DeclarationHandle.Create(Owner + "rank_le_of_embedding"),
                H("The generator bound from coordinate projections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each coordinate image in the complex units is finite and cyclic. Induct on the number of coordinates, using the remaining coordinates on the kernel of the first projection. Lifting a generator of the image and adjoining generators of the kernel gives the rank bound."))),
                DescribeRole.Theorem)),
        []));
}
