using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanCubicRootDisplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic displacement from the quadratic Nyman balance",
        H("Cubic displacement from the quadratic Nyman balance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-integral-error"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error"),
                H("Identify the cubic term in the actual integral balance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take 0 < p < q and x ≤ 1/2. Write a = 1−x, S = p²+q², N = pq(p+q), and M and K for the first-order and cubic gap masses of (p,q). Let I(x) be the scaled integral and B(x) the two-term approximation to N I(x)."
                    + " " + "The difference I(x) − B(x)/N is 4/π times the integral of Q(u) R₂(a,u²) over u > 0, where Q(u) = u⁴/((u²+p²)(u²+q²)). Write Cⱼ(a) = Rⱼ(a,0) and Jⱼ(a) for 4/π times the integral of Rⱼ(a,u²) over u > 0."
                    + " " + "Define B₂(x) = B(x) + N [J₂(a) − 2 C₂(a) M + J₃(a) S]."
                    + " " + "Then E = C₃(a) K − (B₂(x) − N I(x))/N satisfies 0 ≤ E ≤ J₄(a) S²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-balance-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit"),
                H("Read the normalized cubic imbalance at an actual zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix k and let t tend to 0 from the right. Assume q(t) tends to zero and eventually 0 < p(t) < q(t), z(t) lies in (0,1−q(t)²), and the order-k residual derivative at z(t) vanishes for sampling depths 1, 1−p(t)², and 1−q(t)²."
                    + " " + "An eligible zero forces k to be odd. At such a zero the scaled pole numerator P̃ satisfies P̃(z)/z^(k+2) = I(z). Then (B₂(z) − N P̃(z)/z^(k+2))/(N K) tends to C₃(1)."
                    + " " + "Partial fractions give K = 2(q⁵−p⁵)/(q²−p²) ≥ 2q³. The quartic error divided by K is bounded by a constant times q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-quadratic-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root"),
                H("Existence and uniqueness for the quadratic truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix k and let t tend to 0 from the right, with q(t) tending to zero and eventually 0 < p(t) < q(t). With λ = N^(1/(k+2)) and c = (2(k+1))^(1/(k+2)), set F₂(y) = y^(k+2) B₂(λ y) − P̃(λ y)."
                    + " " + "On the rescaled interval [c/2, 3c/2], the two-term balance has a uniform positive secant lower bound."
                    + " " + "The correction at the moving depth is uniformly Lipschitz and is multiplied by N tending to zero."
                    + " " + "The corrected balance is eventually continuous and strictly increasing, and its limiting values at the two ends have opposite signs. The root lies in the open interval and is unique on the closed interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-root-displacement"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement"),
                H("The signed displacement at the cubic gap scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the actual-zero hypotheses above, take any w that eventually satisfies F₂(w) = 0 and w in [c/2, 3c/2]. Then (z − λ w)/(λ N K) tends to c C₃(1)/(2(k+2))."
                    + " " + "The actual and truncated roots both tend to c in rescaled coordinates."
                    + " " + "The secant of the two-term balance tends to 2(k+2)c^(k+1), and the secant contribution of the quadratic correction tends to zero."
                    + " " + "At the rescaled actual zero, multiplying the pole imbalance by (z/λ)^(k+2) gives the limit c^(k+2) C₃(1) after division by N K. Dividing by the positive limiting slope gives the stated displacement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-cubic-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_cubic_gap_root"),
                H("Existence and uniqueness for the cubic truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix k and let t tend to zero from the right, with q(t) tending to zero and eventually 0 < p(t) < q(t). Define B₃(x) = B₂(x) − N C₃(1−x) K and F₃(y) = y^(k+2) B₃(λ y) − P̃(λ y)."
                    + " " + "The additional term retains a uniform Lipschitz bound before multiplying by N. The same positive secant estimate and the endpoint signs give an eventual root in (c/2, 3c/2) that is unique in [c/2, 3c/2]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quartic-root-displacement"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quartic_gap_root_displacement"),
                H("The signed displacement at the fourth-order gap scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the actual-zero hypotheses above, take a family w that eventually solves F₃(w) = 0 in [c/2, 3c/2]. Put h₂ = p⁴+p²q²+q⁴. Then (z − λ w)/(λ N h₂) tends to −c J₄(1)/(2(k+2))."
                    + " " + "At the actual zero B₃(z) − N P̃(z)/z^(k+2) = −N A₂, where A₂ is the fourth-order integral residual at depth 1−z. The normalized numerator in rescaled coordinates tends to −c^(k+2) J₄(1)."
                    + " " + "Both rescaled roots tend to c. The secant tends to 2(k+2)c^(k+1), with a vanishing contribution from the correction. The limit applies even when the gap ratio has no limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection"))
        ]));
}
