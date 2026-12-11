using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WeightedDifferenceDeterminantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent differences give exact linear coordinates for the positive-weight zero-sum hyperplane.",
        H("Weighted difference determinant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-difference-determinant"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WeightedDifferenceDeterminant.weighted_difference_determinant"),
                H("Reconstruction and weighted Jacobian"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix n+1 positive sample weights, with the final weight distinguished. Every vector of n prescribed adjacent differences has a unique sample vector with those differences and weighted sum zero. The reconstruction subtracts suffix sums from a common weighted centering constant. This also covers n=0.")),
                    Paragraph(Text("After multiplying the samples by their weights and omitting the terminal coordinate, the resulting vector equals the explicit matrix acting on the differences. The matrix has a diagonal weight factor, a rank-one centering correction, an upper triangular suffix-sum factor, and an overall minus sign. The determinant lemma gives the absolute Jacobian as the product of all n+1 weights divided by their sum.")),
                    Paragraph(Text("The coherent-cell volume comparison applies this identity to the retained momentum samples of a fixed weighted configuration. The subsequent Fourier sampling factor and volume estimates are mathematical steps in that experiment. [Conditional momentum volume](https://github.com/the-omega-institute/trureturing-experiments/pull/2877)"))),
                DescribeRole.Theorem)
        ), []));
}
