using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics;

internal sealed class NymanQuarticRootDisplacementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanQuarticRootDisplacement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth-order displacement from the cubic Nyman balance",
        H("Fourth-order displacement from the cubic Nyman balance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-fourth-remainder"),
                DeclarationHandle.Create(Prefix + "pairFourthResidual_tendsto"),
                H("The fourth-order remainder along ordered two-gap paths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix m and let the depth a tend to a₀ > 0 along any filter. Suppose q tends to zero and eventually 0 ≤ p < q. For two gaps, put h₂ = p⁴+p²q²+q⁴. Then A₂/h₂ tends to J₄(a₀)."
                    + " " + "The nonnegative deficit h₂−H₂ has half-line mass K₂ = 2(q⁷−p⁷)/(q²−p²), with factor 4/π in the integral. The two-point divided difference gives 2q ≤ K₂/h₂ ≤ 7q/3."
                    + " " + "Since 0 ≤ R₄(a,u²) ≤ C₄(a), the difference J₄(a)−A₂/h₂ lies between zero and (7q/3) C₄(a). The depth comparison bounds C₄(a) and makes J₄ continuous near a₀."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-cubic-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanQuarticRootDisplacement.eventually_unique_cubic_gap_root"),
                H("Existence and uniqueness for the cubic truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix k and let t tend to zero from the right, with q(t) tending to zero and eventually 0 < p(t) < q(t). Set N = pq(p+q), λ = N^(1/(k+2)) and c = (2(k+1))^(1/(k+2)). Use the depth exponent m = k+1. Write Rⱼ(a,s) for the corresponding resolvent remainder, C₃(a) = R₃(a,0) for its cubic coefficient, and J₄(a) for 4/π times the integral of R₄(a,u²) over u > 0. Let K be the cubic gap mass 2(q⁵−p⁵)/(q²−p²). Use the quadratic approximation B₂ and exact pole numerator P̃ from the cubic-displacement comparison. Define B₃(x) = B₂(x) − N C₃(1−x) K and F₃(y) = y^(k+2) B₃(λ y) − P̃(λ y)."
                    + " " + "The additional term retains a uniform Lipschitz bound before multiplying by N. The same positive secant estimate and the endpoint signs give an eventual root in (c/2, 3c/2) that is unique in [c/2, 3c/2]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quartic-root-displacement"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanQuarticRootDisplacement.quartic_gap_root_displacement"),
                H("The signed displacement at the fourth-order gap scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let z eventually be a zero of the order-k residual derivative in (0,1−q²) for sample depths 1, 1−p², 1−q². Use the same gap path and depth exponent m = k+1. Take a family w that eventually solves F₃(w) = 0 in [c/2, 3c/2]. Put h₂ = p⁴+p²q²+q⁴. Then (z − λ w)/(λ N h₂) tends to −c J₄(1)/(2(k+2))."
                    + " " + "At the actual zero B₃(z) − N P̃(z)/z^(k+2) = −N A₂, where A₂ is the fourth-order integral residual at depth 1−z. The normalized numerator in rescaled coordinates tends to −c^(k+2) J₄(1)."
                    + " " + "Both rescaled roots tend to c. The secant tends to 2(k+2)c^(k+1), with a vanishing contribution from the correction. The limit applies even when the gap ratio has no limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement"))
        ]));
}
