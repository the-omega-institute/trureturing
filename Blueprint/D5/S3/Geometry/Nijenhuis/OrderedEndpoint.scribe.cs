using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class OrderedEndpointDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/OrderedEndpoint";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite simple endpoint of any ordered wall approach at common Hamiltonian levels.",
        H("Finite endpoints of ordered Hamiltonian trajectories"),
        Blocks(
            Describe.Lean(DescribeId.Create("orderedendpoint-approaches-zero"),
                DeclarationHandle.Create(Module + ".ApproachesZero"), H("A vanishing tail on a time interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a set I of real times and a function y from the reals to the reals, ApproachesZero(I,y) means that for every real ε > 0 there is a u ∈ I such that every t ∈ I with u ≤ t satisfies |y(t)| < ε. The witness ensures I is nonempty and permits an initially unbounded I."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("orderedendpoint-configurationfield"),
                DeclarationHandle.Create(Module + ".configurationField"), H("Projected velocity in companion coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real polynomial c and phase s = ((w,z),(πw,πz)) with z ≠ 0, the configuration part of the original Hamiltonian field at s equals (πz,πw+wπz). The proof uses the Fréchet derivative of ring inversion at a unit and analyticity of polynomial evaluation in the matrix algebra."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orderedendpoint-originalendpoint"),
                DeclarationHandle.Create(Module + ".originalEndpoint"), H("Every ordered zero approach reaches a finite simple wall"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real polynomial c with c(0) > 0, natural degree greater than two and positive leading coefficient, take any real levels E,J, open convex real set I, phase curve η and σ ∈ {1,−1}. At every t ∈ I write η(t) = ((w,z),(πw,πz)) and assume z ≠ 0, w²−4z > 0, η′(t) equals σ times the original Hamiltonian field at η(t), H(η(t)) = E and F(η(t)) = J. Let ((x(t),y(t)),(p(t),r(t))) = orderedRoots(η(t)). Assume ApproachesZero(I,y).")),
                    Paragraph(Text(
                        "There exist real T,a,p₀ such that T is the least upper bound of I, a > 0 and p₀²/2+c(a)/a = aE−J. In the left-hand neighborhood filter of T, x(t) tends to a, y(t) tends to zero and p(t) tends to p₀. The centered curve q ↦ η(T−q) satisfies OriginalSide(c,E,J,a,p₀,−σ), including its joint limit of the original base and tangential momentum.")),
                    Paragraph(Text(
                        "The pole forces the lower root to approach from below. If both roots approach zero from below, the separated level equations force their positive ordered gap to increase near the endpoint, which excludes the double-zero corner."))),
                DescribeRole.Theorem))));
}
