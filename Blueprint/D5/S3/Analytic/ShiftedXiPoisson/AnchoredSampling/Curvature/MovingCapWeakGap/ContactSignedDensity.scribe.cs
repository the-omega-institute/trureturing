using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactSignedDensityDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed density of the physical Hessian sublevel",
        H("Two inverse angles at a finite threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-signed-density"),
                DeclarationHandle.Create(Moving + "ContactSignedDensity.moving_cap_contact_signed_density"),
                H("Exact finite-scale joint density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Use t>0, a cap in [0,1], and weights (1,0,t⁵). "
                        + "Sample the ordered depths and the full circle with Lebesgue measure. "
                        + "Keep samples whose directional Hessian lies below the given threshold. "
                        + "The observed coordinates are the scaled depths (r,q) and signed angle "
                        + "b=det(d,d_sample)/t from a fixed unit reference direction d.")),
                    Paragraph(Text(
                          "For |tb|<1, the two inverse angles are arcsin(tb) and π−arcsin(tb). "
                        + "Each branch contributes density 2t³/√(1−(tb)²) if the restored depths "
                        + "are feasible and the branch direction passes the Hessian threshold. "
                        + "The density vanishes outside |tb|<1. "
                        + "The endpoint angles have zero Lebesgue measure.")),
                    Paragraph(Text(
                          "The affine depth map contributes a factor 2t². "
                        + "On each arc the inverse sine gives the remaining factor t/√(1−(tb)²). "
                        + "The equality holds as an identity of measures before normalization. "
                        + "A finite positive conditioning mass gives the conditional probabilities "
                        + "by dividing the integral over each Borel event by the total mass."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSublevelVolume"))]));
}
