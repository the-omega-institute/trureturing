using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class VorticityVarianceThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic mode bracket forces a sharp tradeoff between two variance sums.",
        H("Weighted strain and vorticity variances"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vorticity-variance-threshold"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold.variance_threshold"),
                H("The exact summability threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At positive integer mode k, the two nonnegative variances have product at least one quarter of the squared bracket. The bracket has magnitude b times k squared, with b positive.")),
                    Paragraph(Text("After applying the Sobolev weights, the sum of the two variances dominates b times k to the power s plus t plus two. The p-series test forces s plus t to be strictly less than minus three.")),
                    Paragraph(Text("The balanced choices share a factor of b over two times k squared. The remaining powers of k have opposite exponents t minus s and s minus t. Their weighted powers coincide and the original uncertainty product is attained at every mode."))),
                DescribeRole.Theorem)
        ), []));
}
