using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassLocalStabilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local trace-distance stability for six address readings",
        H("Local trace-distance stability for six address readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-readings-local-trace-distance"),
                DeclarationHandle.Create(Owner + ".local_trace_distance_bound"),
                H("A square-root bound on distance to the nearest pure state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a positive semidefinite, trace-one matrix on the eight addresses. Suppose each of its six normalized address masses is within delta of the reference readings (7/48, 5/48, 1/12, 1/6, 5/24, 7/24), with delta at most one millionth. The absolute error in any slot implies delta is nonnegative. A nearest pure state exists and its trace distance is at most 600 times the square root of delta.")),
                    Paragraph(Text("Each coarse mass sums two readings. Bounds for the three shares and the coarse cosine give a linear bound on the residual measured at parameter one half. The spectral estimate and the closest pure spectral projector turn this into the trace-distance bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-exact-boundary-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_exact_coarse_trace_distance"),
                H("A linear distance bound at exact coarse saturation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose that the cross-side mass equals twice the geometric mean of the two side masses. When all six readings lie within δ of the reference table and δ is at most one millionth, a nearest pure-state projector lies within trace distance 98304 δ. The same projector minimizes distance over all pure states."))),
                DescribeRole.Theorem))));
}
