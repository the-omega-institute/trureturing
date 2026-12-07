using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class WeightedHuangHalfResidualDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shifted Huang operator on a coordinate half",
        H("The shifted Huang operator on a coordinate half"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-half-flip-preimage"),
                DeclarationHandle.Create(Module + ".shifted_halfFlip_preimage"),
                H("A signed half-flip constructs a preimage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a coordinate of weight one, the half-flip anticommutator is the identity. " +
                    "The opposite shift signs cancel its two scalar terms, giving a preimage over any commutative ring."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-image-eq-kernel"),
                DeclarationHandle.Create(Module + ".shifted_image_eq_kernel"),
                H("The two shifted operators are exact"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the sum of squared weights is the square of the shift, the shifted operators compose to zero. " +
                    "The explicit half-flip preimage proves equality of the image and kernel without division by the shift."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-eq-zero-iff-coordinate-half"),
                DeclarationHandle.Create(Module + ".shifted_eq_zero_iff_coordinate_half"),
                H("One coordinate half detects a shifted residual"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the residual vanishes on the half read by the signed half-flip, the explicit preimage is zero. " +
                    "For the Huang eigenvalue equations in Hong, Wu and Xia, arXiv:2610.09483, Problem 2, this reduces the signed residual test to one coordinate half before reduction in any characteristic."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang"))]));
}
