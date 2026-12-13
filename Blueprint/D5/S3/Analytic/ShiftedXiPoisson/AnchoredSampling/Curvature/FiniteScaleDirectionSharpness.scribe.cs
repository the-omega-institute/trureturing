using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleDirectionSharpnessDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp squared direction error at finite scale",
        H("Direction exponent at the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-direction-exponent-witness"),
                DeclarationHandle.Create(
                    Curvature + "FiniteScaleDirectionSharpness.finite_scale_direction_exponent_witness"),
                H("A feasible sample family attaining the squared direction scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the unique real root of 40−76ρ+53ρ²−24ρ³=0. "
                        + "Fix cap ρ and weights (1,0,t⁵). "
                        + "Set A=(30ρ²−33ρ+36)/(1−ρ), D=ρ(76−106ρ+72ρ²)/(4(1−ρ)²), "
                        + "and b=(ρ²−2ρ+4)/(4(2−ρ)(1−ρ)). "
                        + "Let z minimize F₀(y)=(A+D)y²+b/y³ over y>0 and set P=F₀(z)>0. "
                        + "For sufficiently small ε>0 use t=ε³ and the depths (1−2t z,1). "
                        + "There is a Euclidean unit direction d with normalized squared error "
                        + "(d₁+d₂)²/(t²P)=2ε²/P. Let H be the directional Hessian of the "
                        + "cap-normalized cost at the selected sample. Let Q be its infimum over "
                        + "all depth pairs 0<u<v≤1 and all Euclidean unit directions at the same "
                        + "cap and weights. Then 0<Δ=t+(H−Q)/(t²P)≤Cε² for a common finite C.")),
                    Paragraph(Text(
                        "Mix the anti-diagonal and mean unit directions with coefficients "
                        + "√(1−a²) and ±a, where a=tε, and choose the sign with smaller Hessian. "
                        + "Their average cancels the bilinear terms. The anti-diagonal recovery "
                        + "error is O(t) after normalization. In the mean direction the leading "
                        + "collision term vanishes and the weighted remainder is O(t³). The "
                        + "anchor Hessian is bounded by continuity at the collision point. "
                        + "The resulting family rules out a uniform O(Δᵅ) squared direction "
                        + "bound for any α>1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleGapComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeightedComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeakGapInfimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "PureAnchorCurvatureLimit"))
        ]));
}
