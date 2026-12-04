using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanTruncatedBalanceDisplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Displacement from the truncated Nyman balance",
        H("Retain the exact pole and two integral terms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eventually-unique-truncated-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement.eventually_unique_truncated_root"),
                H("The truncated balance has a unique nearby root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix a natural order k and put m = k+1 and d = k+2. "
                        + "As ε tends to zero from above, let p and q vary with ε. "
                        + "Assume q tends to zero and 0 < p < q eventually. "
                        + "Write N = pq(p+q), λ = N^(1/d) and c = (2m)^(1/d). "
                        + "For a = 1−x, the first two normalized integral terms are "
                        + "B(x) = 2a^(−m) − 2pq[2a^(−m) + ma^(−m−1)]. "
                        + "If P(x) is the pole multiplied by x^d, the truncated balance is "
                        + "F(y) = y^d B(λy) − P(λy).")),
                    Paragraph(Text(
                        "On the compact interval [c/2, 3c/2], the derivative of the limiting balance "
                        + "is 2dy^(d−1), which is bounded away from zero. "
                        + "The derivative formula is continuous in the two gaps and the scale at zero, "
                        + "so one neighborhood of zero in the parameter space suffices for the whole interval. "
                        + "The endpoint values tend to values of opposite sign. For every sufficiently small positive ε, "
                        + "there is exactly one zero of F in [c/2, 3c/2]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-depth-root-displacement"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement.moving_depth_root_displacement"),
                H("The second resolvent coefficient supplies the signed displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Assume k is odd. Let z and w vary with ε under the same gap assumptions. "
                        + "For all sufficiently small positive ε, take z in (0, 1−q²) to be a zero "
                        + "of the k-th residual derivative for depths 1, 1−p² and 1−q². "
                        + "Let w satisfy F(w) = 0 in [c/2, 3c/2] for each such ε. "
                        + "If C is the centered second coefficient at zero depth, then "
                        + "(z−λw)/(λN) tends to −cC/(2d). The coefficient C is twice the sum from j = 0 "
                        + "through k+2 of (k+3−j) binom(2j,j)/4^j.")),
                    Paragraph(Text(
                        "The leading threshold scale gives z/λ → c. At the truncated root the ratio "
                        + "P(λw)/B(λw) is w^d and tends to 2m, so w also tends to c. "
                        + "At y = z/λ the centered second correction gives F(y)/N → −c^d C. "
                        + "The mean value theorem compares F(y) with F(w) = 0 using a point between the roots. "
                        + "That point also tends to c, so the derivative tends to 2dc^(d−1). "
                        + "Their quotient yields the signed limit.")),
                    Paragraph(Text(
                        "The gap ratio can vary without a limit. The scale of this displacement is λN "
                        + "relative to the root retaining the exact pole and the two moving-depth integral terms."))),
                DescribeRole.Theorem)
        ),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale"))
        ]));
}
