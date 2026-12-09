using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class StationarySliceTaylorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic expansion along stationary slices",
        H("Uniform remainder in the displacement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stationary-slice-remainder"),
                DeclarationHandle.Create("D5/S3/Analytic/Asymptotics/StationarySliceTaylor"
                    + ".stationary_slice_remainder"),
                H("The baseline coefficient controls nearby stationary slices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a real function of two real variables, twice continuously "
                        + "differentiable at (0,0). Assume that for q tending to zero from above, "
                        + "F(0,q) − F(0,0) = Uq² + o(q²). Let real functions a(δ) and b(δ) "
                        + "tend to zero as δ tends to zero from above. Assume the derivative of "
                        + "y ↦ F(δ,y) vanishes at a(δ) for all sufficiently small positive δ. "
                        + "Then F(δ,b(δ)) − F(δ,a(δ)) = U(b(δ) − a(δ))² "
                        + "+ o((b(δ) − a(δ))²) in the same limit.")),
                    Paragraph(Text(
                        "The right-hand baseline expansion forces the first slice derivative "
                        + "at the origin to vanish and the second to equal 2U. Taylor's theorem "
                        + "on the interval between the endpoints gives the value difference with the second derivative "
                        + "evaluated at an intermediate point. Joint continuity controls these "
                        + "derivatives as the intervals shrink toward the origin. If the interval "
                        + "has zero length, both the value difference and the remainder are zero."))),
                DescribeRole.Theorem)),
        []));
}
