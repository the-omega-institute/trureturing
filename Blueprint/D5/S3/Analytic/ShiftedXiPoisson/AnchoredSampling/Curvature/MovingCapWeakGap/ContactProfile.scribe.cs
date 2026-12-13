using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Smooth normalized objective for a moving cap",
        H("Extension across zero scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-joint-profile-extension"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap/ContactProfile.moving_joint_profile_extension"),
                H("The smooth moving-cap profile and its zero-scale value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0<ρ<1 and r≠0. Use time, offset, scaled half-gap, and mean deficit "
                        + "coordinates (t,W,r,q), with cap c=ρ/(1−tW). The reduced profile "
                        + "movingJointProfile and the mean-minus-gap separation are both C³ at "
                        + "(0,W,r,q). The separation is positive there.")),
                    Paragraph(Text(
                        "At zero scale the profile is Ar²+b/r³+D(q−W)², where "
                        + "A=anchorScaleCoefficient(ρ,1), b=leadingGap(ρ,1), and "
                        + "D=radialCoefficient(ρ,ρ,1).")),
                    Paragraph(Text(
                        "At a radial root and feasible positive scale, subtract the collision "
                        + "curvature at 1−tW before dividing by t². The rational anchor formula "
                        + "and the regularized outer residue extend jointly in cap and depths. "
                        + "The mixed entry is divisible by t², so the directional gain divided "
                        + "by t² extends with another factor of t²."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "JointDirectionReduction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "BoundaryDepthOptimization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SignedDirectionGain"))
        ]));
}
