using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class OriginalInputDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/OriginalInput";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/bolsinovkonyaevmatveev2026nijenhuis");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full original real Hamiltonian flow approaching the lower zero eigenvalue has a unique local reflected germ.",
        H("Problem 16 in the original real Hamiltonian domain"),
        Blocks(
            Node("ordered-input", "ordered_input_from_cofinal", "A strictly ordered final interval",
                "Let c have the real coefficients a₀ through a₅ and a₀ > 0. Let I be an open convex set of real times, s in I, σ ≠ 0, and η a phase trajectory. At each t in I suppose z ≠ 0, w²−4z ≥ 0 and η′(t) is σ times the original Hamiltonian field of H. Suppose every ε > 0 and v in I admit a t in I with t ≥ v and |λ₂(t)| < ε.",
                "There exists u in I such that on I ∩ (u,∞) the trajectory has z ≠ 0 and w²−4z > 0, satisfies the same equation, and has H and F equal to their respective values at s. For every ε > 0 there is v in I ∩ (u,∞) such that |λ₂(t)| < ε for every t there with t ≥ v.",
                "The lower-root level identity makes the normal separated momentum nonzero in a fixed strip around zero. At a repeated eigenvalue the derivative of the discriminant would then be nonzero, contradicting local nonnegativity at an interior point. The lower root has a nonzero derivative in the strip, so cofinal visits give a witnessed tail."),
            Describe.Lean(
                DescribeId.Create("nijenhuis-original-input-problem16-real"),
                DeclarationHandle.Create(Module + ".problem16_real"),
                H("Local reflection for the real monic quintic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take any real monic polynomial c of degree five with c(0) > 0, any open convex real time interval I containing a point s, and σ equal to 1 or −1. For a phase curve η(t) = ((w(t),z(t)),(πw(t),πz(t))), require z(t) ≠ 0, w(t)²−4z(t) ≥ 0 and η′(t) = σ XH(η(t)) at every t in I, where XH is the original Hamiltonian field. Let λ₁ ≥ λ₂ be the real companion roots. For every ε > 0 and v in I require a t in I with t ≥ v and |λ₂(t)| < ε. Set E = H(η(s)) and J = F(η(s)).")),
                    Paragraph(Text("There exist real T,a,p with T the least upper bound of I, a > 0 and p²/2+c(a)/a = aE−J. As t tends to T from below, λ₁, λ₂ and the upper separated momentum tend to a, zero and p. The phase curve q ↦ η(T−q) satisfies OriginalSide and WallProfile at side −σ.")),
                    Paragraph(Text("There is an outgoing phase curve satisfying OriginalSide and WallProfile at side σ with the same c,E,J,a,p. Every curve satisfying OriginalSide at those outgoing parameters agrees with it for all sufficiently small q > 0. Both sides have limiting configuration (−a,0) and limiting tangential wall covector −p dw. Their original πz diverges in magnitude and (−λ₂)³/q² tends to 9c(0)/(2a²). In increasing Hamiltonian time their projected velocity rays are −σ and σ times the ray represented by (1,−a), with normalization as in WallProfile.")),
                    Paragraph(Text("For each real P with P² = 8c(0), there exist a lifted curve γ, a radius b and an inverse S satisfying PhysicalLift(c,E,J,a,p,P,γ,b,S). With u the lifted normal coordinate and C the integral of u² from zero to lifted time τ, C(τ)/τ³ tends to c(0)/(6a²) as nonzero τ tends to zero. For all sufficiently small q > 0, the time t = −σq lies in (C(−b),C(b)), S(t) lies in (−b,b), −σS(t) > 0, u(S(t)) ≠ 0 and S′(t) = 1/u(S(t))². The incoming and outgoing values are Φ(γ(S(−σq))) and Φ(γ(S(σq))) for all sufficiently small q > 0.")),
                    Paragraph(Text("The lift starts at ((a,0),(p,P)), with u′(0) = −P/(4a), and u(S(t))πz(t) tends to −P/(2a) in punctured physical time. Opposite choices of P give the same physical germs by signed_lifts_compatible.")),
                    Paragraph(Text("The paper's five-distinct-real-root case is included, together with the case p = 0 and multiple roots of the separation polynomial. The cotangent divergence rules out a continuous finite phase-space extension. The theorem concerns the local real Hamiltonian ODE at the lower zero eigenvalue."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bolsinov-konyaev-matveev-2026-problem-16"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string name, string heading, params string[] prose) =>
        Describe.Lean(DescribeId.Create("nijenhuis-original-input-" + id),
            DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks([.. prose.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
