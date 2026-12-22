using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticUniformDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform removal cap and a quadratic readout give an exact piecewise slope envelope.",
        H("The quadratic slope envelope for a uniform cap"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-uniform-envelope"),
            DeclarationHandle.Create(Gid + ".quadratic_uniform_envelope"),
            H("Two tails, one tail, and an exterior affine branch"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On the carrier [−1,1] use the readout −t² and Lebesgue measure with positive "
                    + "density κ as the removal cap. For budget B ≥ 0 write m = min(B, 2κ), "
                    + "q = m/κ, r = 1 − q/2 and s = |b|. The attainable maximum uses the original "
                    + "budget, with equal addition and removal mass.")),
                Paragraph(Text(
                    "For s ≤ q the envelope is κs²/2 + 2κ(1−r³)/3. For q ≤ s ≤ 2 it is "
                    + "ms²/4 + κ(q−q²/2)s + κ(q−q²+q³/3). For 2 ≤ s it is "
                    + "m(s−1) + κ(q−q²/2)s + κ(q−q²+q³/3). The formulas agree at both thresholds "
                    + "and cover zero budget and saturation.")),
                Paragraph(Text(
                    "For a nonnegative slope, place the addition at the clipped vertex. The "
                    + "strict cutoff consists of the two tails outside the middle interval of "
                    + "radius r about the vertex while that middle interval fits in the carrier. "
                    + "The strict cutoff then becomes the right tail of length q. Each removes "
                    + "mass m and the cutoff certificate reduces to the restricted quadratic "
                    + "integral. Reflection preserves the cap and the value at the opposite slope."))),
            DescribeRole.Theorem))));
}
