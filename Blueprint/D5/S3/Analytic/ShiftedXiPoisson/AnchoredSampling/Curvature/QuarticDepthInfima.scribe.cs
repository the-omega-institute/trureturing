using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class QuarticDepthInfimaDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Absolute fourth-order corrections of the two depth infima",
        H("The two depth infima through fourth order at the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quartic-depth-infima"),
                DeclarationHandle.Create(Curvature + "QuarticDepthInfima.quartic_depth_infima"),
                H("Absolute fourth-order coefficients at the radial threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be a real root of N(c)=40−76c+53c²−24c³ and take weights (1,0,t⁵). "
                        + "Write I_g(t) for the infimum over depths 0<u<v≤1 in the Euclidean unit "
                        + "direction (−1,1)/√2. Write I(t) for the infimum over the same depths "
                        + "and all Euclidean unit directions. Both use the cap-normalized Hessian.")),
                    Paragraph(Text(
                        "Let a(m)=anchorScaleCoefficient(ρ,m), d(m)=radialCoefficient(ρ,ρ,m), "
                        + "b(m)=leadingGap(ρ,m), and f(m)=diagonalCurvature(ρ,m). The scalar profile "
                        + "F(r)=(a(1)+d(1))r²+b(1)/r³ has a unique positive minimizer z and minimum P, with 2(a(1)+d(1))z⁵=3b(1). "
                        + "Set L=−z³(a′(1)+d′(1))−b′(1)/z² and K=−2d(1)z². The coefficient K is negative. Define G>0 as the "
                        + "mean minus anti-diagonal Hessian at repeated depth 1 with weights (1,0,0).")),
                    Paragraph(Text(
                        "Let S be the boundary profile, a local C³ extension near each (0,r) with r>0 "
                        + "of the anti-diagonal Hessian at depths (1−2tr,1) after subtracting f(1) "
                        + "and dividing by t² for t,r>0 and 2tr<1. "
                        + "Put U(r)=∂ₜS(0,r) and V(r)=½∂ₜₜS(0,r), and M=−3z²(a′(1)+d′(1))+2b′(1)/z³. For every r>0, "
                        + "U(r)=−r³(a′(1)+d′(1))−b′(1)/r², so U(z)=L and U′(z)=M. The limit of "
                        + "(J(t)−f(1)−t²P−t³L)/t⁴ as t decreases to zero is "
                        + "Q=V(z)−M²/(2F″(z)) for J=I_g and Q−K²/G<Q for J=I. "
                        + "Here F″(z)=2(a(1)+d(1))+12b(1)/z⁵.")),
                    Paragraph(Text(
                        "The root condition cancels the linear radial term. For a cap c with ρ<c<1, a fixed "
                        + "feasible trial lies below diagonalCurvature(c,1) at zero outer weight. Its strict advantage "
                        + "persists for small t. The exact anchor split and the regularized outer residue extend the "
                        + "normalized Hessian smoothly near the limiting depths. The cubic path limit gives the "
                        + "time derivative at every positive boundary radius. The derivative "
                        + "in the normalized mean deficit at fixed half-gap is 2zd(1)>0 there. "
                        + "Hence along localized paths moving to the depth boundary cannot increase the "
                        + "restricted objective. On that boundary the smooth stationary branch "
                        + "through z locally minimizes because F″(z)>0. Comparing it with t⁵-approximate "
                        + "minimizers of the full restricted infimum bounds the value error by t⁵. "
                        + "The second derivative of the optimized boundary value gives the correction "
                        + "to V(z), and the known relative directional gain gives the joint coefficient."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "BoundaryDepthOptimization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "CubicDepthInfima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "GlobalDirectionGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeakGapLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapWeakGap"))
        ]));
}
