using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class SignedDirectionGainDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional gain at fixed weak-gap recovery depths",
        H("The optimizing direction at the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-directional-gain"),
                DeclarationHandle.Create(Curvature + "SignedDirectionGain.signed_directional_gain"),
                H("Positive fourth-order gain and signed second-order tilt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be a real root of N(c)=40−76c+53c²−24c³ and fix z>0. "
                        + "Use cap ρ, weights (1,0,t⁵), and the depth pair (1−2tz,1). "
                        + "Write Hₜ for the directional Hessian of the cap-normalized cost at this pair. "
                        + "Use the orthonormal mean and gap directions u=(1,1)/√2 and v=(−1,1)/√2. "
                        + "Set Aₜ=Hₜ(u), Qₜ=Hₜ(v), and Bₜ=(Hₜ(0,1)−Hₜ(1,0))/2. "
                        + "Let λₜ be the infimum of Hₜ(au+bv) over a²+b²=1 at the specified depths.")),
                    Paragraph(Text(
                        "Let G be the pure anchor Hessian in direction u minus its value in "
                        + "direction v at (1,1), and K=ρN′(ρ)z²/(2(1−ρ)²). Then G>0 and K<0. "
                        + "As t tends to zero through positive values, Aₜ−Qₜ tends to G, "
                        + "Bₜ/t² tends to K, and (Qₜ−λₜ)/t⁴ tends to K²/G. There exist real "
                        + "functions aₜ and bₜ such that for all sufficiently small t>0 the depth "
                        + "pair is feasible, bₜ>0, aₜ²+bₜ²=1, and Hₜ(aₜu+bₜv)=λₜ. "
                        + "The signed mean component satisfies aₜ/t²→−K/G.")),
                    Paragraph(Text(
                        "The two coordinate directions have the same leading inverse-cube "
                        + "collision coefficient. The weighted outer mixed entry is therefore "
                        + "O(t³). The anchor polynomial gives the second-order coefficient K. "
                        + "For Dₜ=Aₜ−Qₜ>0, the gain is "
                        + "Eₜ=2Bₜ²/(√(Dₜ²+4Bₜ²)+Dₜ). Completing the square shows that "
                        + "the normalized vector proportional to (−Bₜ,Dₜ+Eₜ) attains "
                        + "λₜ=Qₜ−Eₜ at the same depths."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleDirectionSharpness")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleGapComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "PureAnchorCurvatureLimit"))
        ]));
}
