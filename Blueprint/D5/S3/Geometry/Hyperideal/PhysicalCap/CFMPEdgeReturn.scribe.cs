using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPEdgeReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Edge return of oriented hyperideal seam unfoldings",
        H("Edge return of oriented hyperideal seam unfoldings"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-edge-normal-schur"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.normal_entries"),
                H("The edge-normal Gram has the physical angle numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Project both incident face rays away from the common two-endpoint Gram. The three residual entries have the same positive denominator. Their normalized mixed entry is exactly the physical cosine quotient, with its sign retained."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-edge-seam-signed-map"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.from_metric_side"),
                H("The actual omitted-coordinate sign fixes the normal map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Gram isometry carries the outgoing ray to the incoming ray and carries its perpendicular to the correct side. The sign of the omitted coordinate distinguishes the actual continuation from the other orthogonal completion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-edge-seam-full-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.metric_side_ring"),
                H("A full sector turn has trivial axial-normal return"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Angular increments add under successive seam maps. One genuine full turn removes the normal rotation. Both axial coordinates are fixed at every step, so no residual longitudinal translation or reversal remains. This statement is not a global metric quotient theorem."))), DescribeRole.Theorem))));
}
