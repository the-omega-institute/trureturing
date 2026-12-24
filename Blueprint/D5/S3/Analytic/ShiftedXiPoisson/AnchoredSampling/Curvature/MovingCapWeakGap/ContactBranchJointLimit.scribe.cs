using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchJointLimitDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint small-scale and small-excess asymptotics of angular disagreement",
        H("The weighted ellipse with a moving depth boundary"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nominal-joint-branch-limit"),
                DeclarationHandle.Create(Moving + "ContactBranchJointLimit.nominal_joint_branch_limit"),
                H("Joint limit of the signed-chart disagreement volume"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a root ρ of anchorRadialNumerator, set A=anchorScaleCoefficient(ρ,1), "
                        + "B=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1), k=(3B/(2A))^(1/5) and "
                        + "G₀=jointSeparation(ρ,(0,k,k)). Use the nominal cap ρ/(1−tk) and weights "
                        + "(1,0,t⁵). Let E(t,s²) be the set of (r,q,b) with |tb|<1 where exactly one "
                        + "of arcsin(tb) and π−arcsin(tb) passes the depth and strict Hessian tests "
                        + "at Q+s²t². The tests use the restored depths (1−t(q+r),1−t(q−r)) and "
                        + "an eventually attaining reference direction. Volume is Lebesgue measure "
                        + "in the coordinates (r,q,b).")),
                    Paragraph(Text(
                          "Write M=W*′(0)<0 for the contact slope. If s tends to zero through "
                        + "positive values and t/s tends to a finite L as t tends to zero from above, "
                        + "vol(E(t,s²))/(ts³) tends to 8Dk/G₀ times the integral of |v| over "
                        + "5Au²+Dv²<1 and u−v≤(−M)L. If t/s tends to infinity, the integral "
                        + "covers the full ellipse. The value at L=0 is 16k/(3G₀√(5A)). At "
                        + "(−M)L≥√(1/(5A)+1/D), including the infinite-rate case, the value is "
                        + "32k/(3G₀√(5A)).")),
                    Paragraph(Text(
                          "Write (r*,q*) for the optimizer in scaled depth coordinates and "
                        + "x₂*=1−t(q*−r*) for its restored upper depth. Then (q*−r*)/t = "
                        + "(1−x₂*)/t² tends to −M. At (r,q)=(r*,q*)+s(u,v), the depth "
                        + "constraint is u−v≤(q*−r*)/s. At feasible centered depths, evaluate "
                        + "the Hessian in the reference direction and subtract Q. Dividing that "
                        + "difference by t²s² gives the limit 5Au²+Dv². The mixed entry vanishes "
                        + "at the reference depth. Its uniform two-point estimate gives 2Dkv "
                        + "after division by t²s.")),
                    Paragraph(Text(
                          "Away from the ellipse and cut boundaries, the exact reflected slice "
                        + "width divided by ts tends to 8Dk|v|/G₀ inside the cut ellipse and to zero "
                        + "outside it. The boundaries have zero area. A fixed ball contains the rescaled depth "
                        + "support, with a uniform bound on the normalized slices. Dominated "
                        + "convergence and the depth area factor s² give the volume limit. "
                        + "The gates agree under reversal of the attaining reference."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchDisagreementCoefficient")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit"))]));
}
