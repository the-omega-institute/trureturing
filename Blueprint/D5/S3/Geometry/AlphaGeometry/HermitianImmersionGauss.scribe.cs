using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlphaGeometry;

internal sealed class HermitianImmersionGaussDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar curvature of a regular immersion into the real Hermitian subspace.",
        H("Gauss formula for Hermitian immersions"),
        Blocks(
            Paragraph(Text(
                "The domain has n² − 1 real coordinates and the ambient real Hermitian space has dimension n². "
                + "The immersion has injective differential on an open region with a differentiable orthogonal unit normal. "
                + "The tangent frame and the normal give a basis there. In this basis an ambient linear map extending "
                + "the normal derivative and killing the normal has tangential block −g⁻¹b and zero normal block.")),
            Node("OrientedImmersion", "Oriented Hermitian immersion",
                "A smooth immersion on an open coordinate region with a differentiable orthogonal unit normal.",
                DescribeRole.Definition),
            Node("OrientedImmersion.rootMetric", "Induced metric",
                "The Gram matrix of the immersion's derivatives along the coordinate basis.", DescribeRole.Definition),
            Node("OrientedImmersion.coordinate_shape_gauss", "Gauss identity",
                "At a point of the region in positive dimension, the scalar curvature equals the square of the ambient shape trace minus the trace of its square."),
            Node("scalarCurvature_congr_nhds", "Local dependence of scalar curvature",
                "Two coordinate metrics agreeing on a neighborhood of a point have equal scalar curvature there.")),
        []));

    private static DocumentBlock Node(
        string name, string title, string prose, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("hermitian-immersion-gauss-" + name.Replace('.', '-').Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
