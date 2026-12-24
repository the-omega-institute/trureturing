using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion;

internal sealed class StrictReunionOrthogonalTransportDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef RoundTransport =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/shifrin2021differential");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Round transport along an orthogonal quarter arc.",
        H("Transport between orthogonal unit quaternions"),
        Blocks(Describe.Lean(
            DescribeId.Create("round-orthogonal-arc-transport"),
            DeclarationHandle.Create(
                "D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport.round_orthogonal_arc_transport"),
            H("Parallel field and its final tangent"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(RoundTransport),
            Blocks(Paragraph(Text(
                "The round arc between orthogonal unit quaternions p and q is cos(t)p + sin(t)q "
                + "for t between zero and π/2. The component of a tangent orthogonal to the arc "
                + "plane stays fixed. The component along the arc velocity follows that velocity. "
                + "The transported field stays tangent and its ambient derivative is normal to "
                + "the sphere. The source explains the construction on the two-sphere. "
                + "The quaternion proof gives the same construction on the three-sphere. "
                + "The endpoint formula supplies the three arc transports in the "
                + "strict native reunion calculation."))),
            DescribeRole.Theorem))));
}
