using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound;

internal sealed class ExactCoarseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral stability for a common frame",
        H("Spectral stability for a common frame"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unit-frame-largest-eigenvalue"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.largest_square_of_unit_frame"),
                H("The largest eigenvalue of a unit Frobenius frame"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive semidefinite matrix of unit Frobenius norm, the dimension times the square of a largest eigenvalue is at least one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-coarse-frame-deficit"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.common_frame_normalized_spectral_deficit"),
                H("Trace-normalized spectral deficit for two decompositions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two decompositions of a common unit Frobenius frame in dimension eight, with any finite set of row indices. Let D bound the sum of the squared Frobenius norms of the centered row residuals. If the square root of D is at most one sixteenth of the leading eigenvalue, the trace-normalized spectral deficit is at most 1536 D."))),
                DescribeRole.Theorem))));
}
