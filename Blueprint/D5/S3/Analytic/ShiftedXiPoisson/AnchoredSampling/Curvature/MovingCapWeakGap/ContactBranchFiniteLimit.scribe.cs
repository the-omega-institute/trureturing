using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchFiniteLimitDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed angular disagreement at finite relative contact rates",
        H("The finite relative-rate contact regime"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-relative-branch-limit"),
                DeclarationHandle.Create(Moving + "ContactBranchFiniteLimit.finite_relative_branch_limit"),
                H("Disagreement volume at a finite offset in units of s"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root ρ and let H=5·anchorScaleCoefficient(ρ,1), "
                        + "D=radialCoefficient(ρ,ρ,1), B=leadingGap(ρ,1), k=(15B/(2H))^(1/5), "
                        + "G₀=jointSeparation(ρ,(0,k,k)), and a=HD/(H+D). The local contact "
                        + "threshold W* satisfies W*(0)=k and is twice continuously differentiable at zero. "
                        + "For all nearby (t,w) with t>0, the Hessian infimum Q is attained. All optimizers "
                        + "share a restored depth pair, and its upper depth equals one exactly when w≤W*(t).")),
                    Paragraph(Text(
                          "For cap ρ/(1−tw) and weights (1,0,t⁵), the signed coordinates are (r,q,b). "
                        + "On |tb|<1 the disagreement set E consists of points where exactly one of "
                        + "arcsin(tb) and π−arcsin(tb) passes the depth and strict Hessian tests at Q+s²t². "
                        + "The restored depths are (1−t(q+r),1−t(q−r)). Let t decrease to zero through "
                        + "positive values, with w→k, s→0 and s eventually positive. If (w−W*(t))/s→L "
                        + "for finite L, then vol(E)/(ts³) tends to 8Dk/G₀ times the integral of |v| "
                        + "over u−v≤max(0,L) and Hu²+Dv²+2a max(0,−L)(v−u)<1. The limit holds "
                        + "for every eventually attaining reference. Volume is Lebesgue measure in the signed chart.")),
                    Paragraph(Text(
                          "The upper-depth deficit and the contact multiplier use the same threshold, "
                        + "as both characterize activity at the actual optimizer. In centered coordinates "
                        + "r=r*+su and q=q*+sv, the rescaled depth gap tends to max(0,L), and μ/s "
                        + "tends to 2a max(0,−L). Complementarity cancels the depth gap at the optimizer "
                        + "in the linear term. The remaining term is 2a max(0,−L)(v−u).")),
                    Paragraph(Text(
                          "The centered mixed entry divided by t²s tends to 2Dkv. The exact reflected "
                        + "slice gives a width of 8Dk|v|/G₀ in the limit after division by ts inside "
                        + "the stated region. The line and the quadratic level have zero planar measure. "
                        + "The depth support and normalized widths have uniform bounds, so dominated "
                        + "convergence applies with depth area factor s². Reversing the reference axis "
                        + "preserves the disagreement event."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchJointLimit"))]));
}
