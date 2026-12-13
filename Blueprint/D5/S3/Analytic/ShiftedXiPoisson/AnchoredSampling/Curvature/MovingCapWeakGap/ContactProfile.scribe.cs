using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional minimization at a moving cap",
        H("Exact reduction on the unit circle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reduced-moving-exact"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap/ContactProfile.reduced_moving_exact"),
                H("Exact moving-cap directional minimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Let c∈(0,1), t>0, and r>0. Let ρ<1 be a root of the radial numerator, with "
                        + "1−tW>0 and c(1−tW)=ρ. Use weights (1,0,t⁵) at the feasible depths "
                        + "(1−tq−tr,1−tq+tr) in the cap-one triangle. Assume the mean Hessian "
                        + "entry exceeds the gap entry.")),
                    Paragraph(Text(
                          "The minimum over Euclidean unit directions equals the collision curvature "
                        + "at 1−tW plus t² times the reduced profile. The specified direction "
                        + "has unit norm and attains this value. The only other equality direction "
                        + "is its negative.")),
                    Paragraph(Text(
                          "Subtract the collision baseline at 1−tW before dividing by t². "
                        + "The critical radial identity factors the mixed entry by t². Minimization "
                        + "on the unit circle then subtracts a directional gain divisible by t⁴. "
                        + "The leading normalized depth profile is Ar²+b/r³+D(q−W)², with "
                        + "A=anchorScaleCoefficient(ρ,1), b=leadingGap(ρ,1), and "
                        + "D=radialCoefficient(ρ,ρ,1)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "JointDirectionReduction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "BoundaryDepthOptimization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SignedDirectionGain"))
        ]));
}
