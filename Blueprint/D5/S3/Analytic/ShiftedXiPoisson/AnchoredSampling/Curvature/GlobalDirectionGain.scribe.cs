using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class GlobalDirectionGainDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional gain between the two depth infima",
        H("Fourth-order directional gain after depth optimization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("global-directional-gain"),
                DeclarationHandle.Create(Curvature + "GlobalDirectionGain.global_directional_gain"),
                H("The gain after minimizing both objectives over feasible depths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be a real root of N(c)=40−76c+53c²−24c³. "
                        + "Fix cap ρ and weights (1,0,t⁵). Let Hₜ(x,d) be the directional "
                        + "Hessian of the cap-normalized cost. Set eₘ=(1,1)/√2 and "
                        + "e_g=(−1,1)/√2. Let I_g(t) be the infimum of Hₜ(x,e_g) over depths "
                        + "x=(u,v) with 0<u<v≤1. Let I(t) be the infimum over the same "
                        + "depth pairs and all Euclidean unit directions. Define "
                        + "G=H₀((1,1),eₘ)−H₀((1,1),e_g).")),
                    Paragraph(Text(
                        "Write A=(30ρ²−33ρ+36)/(1−ρ), D=ρ(76−106ρ+72ρ²)/(4(1−ρ)²), "
                        + "and b=(ρ²−2ρ+4)/(4(2−ρ)(1−ρ)). There exists z>0 minimizing "
                        + "F₀(y)=(A+D)y²+b/y³ over y>0. Then G>0, "
                        + "K=ρN′(ρ)z²/(2(1−ρ)²)<0, and (I_g(t)−I(t))/t⁴ tends to "
                        + "K²/G as t tends to zero through positive values.")),
                    Paragraph(Text(
                        "Select separately a t⁵-approximate minimizer for each infimum. "
                        + "The recovery sample bounds the restricted infimum above, and the "
                        + "finite-scale localization estimate sends both normalized half-gaps "
                        + "and both normalized mean deficits to z. Along any such depth path "
                        + "the scaled mixed entry tends to K and the diagonal separation tends "
                        + "to G. The rationalized two-dimensional minimum gives the same "
                        + "fourth-order gain along both paths. Comparing the two infima at "
                        + "those two paths bounds their difference up to an error of size t⁵."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SignedDirectionGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleGapComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeakGapLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeightedComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeakGapInfimum"))
        ]));
}
