using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation;

internal sealed class CancellationRayCertifiedDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified";
    private const string Expansion = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cutoff coefficient on the cancelling ray",
        H("The cutoff coefficient on the cancelling ray"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cancellation-ray-certified"),
                DeclarationHandle.Create(Module + ".cancellation_ray_certified"),
                H("A strict interval for the quadratic coefficient on the cancelling ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume that the radial numerator vanishes at ρ. Choose the fixed slope λ at which the first-order volume coefficient vanishes. This slope lies strictly above the tangent slope of the contact curve, so d=k+λt−W(t) is positive for sufficiently small positive t.")),
                    Paragraph(Text("The zero-cutoff coefficient B₀ on that ray satisfies 95<B₀<96. For each bounded interval of rescaled cutoff values ℓ, the normalized volume V(ℓ)/(td³) has constant coefficient C₀ and quadratic coefficient B₀+16k√a ℓ/(G√H), with uniform error o(t²) over that interval, the attaining references and their face minima.")),
                    Paragraph(Text("Bracket the radial root and balanced depth, correct the stationary depths through cubic order, and enclose the normalized face value through quadratic order. The finite quadrature uses the same face level throughout. At each of the four cosine nodes, evaluate both signs of the sine and both radial nodes. The checked rational intervals then propagate through the signed angular difference and its Jacobian before multiplication by the angular weights."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Expansion))]));
}
