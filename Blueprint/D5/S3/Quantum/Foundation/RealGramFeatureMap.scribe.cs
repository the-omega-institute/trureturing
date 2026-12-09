using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class RealGramFeatureMapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real Gram kernel of finite rank is represented in that many Euclidean coordinates.",
        H("Real Gram kernels and Euclidean feature maps"),
        Blocks(
            Describe.Lean(DescribeId.Create("feature-map-from-gram-rank"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RealGramFeatureMap.exists_euclidean_of_gram_rank_le"),
                H("A finite Gram rank bound gives a Euclidean feature map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If every finite Gram matrix of a real inner product family has rank at most r, " +
                    "there exists a map to real Euclidean r-space preserving every pairwise inner product. " +
                    "One maximal independent finite subfamily spans the family. Orthonormal coordinates " +
                    "on its span and zero padding give the map."))),
                DescribeRole.Theorem)),
        []));
}
