using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics;

internal sealed class NymanFixedOrderRootDisplacementDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Root displacement at every fixed Nyman truncation order",
        H("Root displacement at every fixed Nyman truncation order"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-gap-integer-coefficient"),
                DeclarationHandle.Create(Prefix + "pairMoment_formula"),
                H("The two-gap integer moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For r ≥ 0 and 0 ≤ p < q, the factorial-normalized integer moment hᵣ is "
                    + "(q^(2r+2) − p^(2r+2))/(q² − p²). Induct on the remainder recurrence and recover the moment by taking the half-line variable to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-gap-half-integer-coefficient"),
                DeclarationHandle.Create(Prefix + "pairHalfIntegerMass_formula"),
                H("The two-gap half-line deficit mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the same r and ordered gaps, Kᵣ is 2(q^(2r+3) − p^(2r+3))/(q² − p²). "
                    + "Integrate the signed difference of the two weighted Cauchy tails with factor 4/π."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-remainder-bound"),
                DeclarationHandle.Create(Prefix + "pairResidual_bound"),
                H("The normalized remainder for coalescing gaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a positive depth a, a natural depth exponent m, r ≥ 1, and 0 ≤ p < q, the normalized remainder satisfies "
                    + "0 ≤ Jᵣ₊₂(a) − Aᵣ/hᵣ ≤ Cᵣ₊₂(a) · (2r+3)q/(r+1), where Cⱼ(a) is the corresponding depth remainder at zero "
                    + "and Jⱼ(a) is its integral mass. Cauchy's mean value theorem bounds the moment ratio Kᵣ/hᵣ before the nodes coalesce."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-truncation-root"),
                DeclarationHandle.Create(Prefix + "eventually_unique_higher_truncated_gap_root"),
                H("Existence and uniqueness for each finite truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix natural numbers k and r, put m = k+1 and d = k+2, and let t tend to zero from the right. "
                    + "Suppose q tends to zero and eventually 0 < p < q. Write N = pq(p+q), λ = N^(1/d) and c = (2m)^(1/d). "
                    + "At a = 1−x, start with B₀ = 2a^(−m) − 2pq[2a^(−m) + ma^(−m−1)] and add "
                    + "N times the sum of hⱼJⱼ₊₂ − Cⱼ₊₂Kⱼ over j < r. "
                    + "For r = 0 the sum is empty. With B the resulting integral approximation and P̃ the exact pole numerator, "
                    + "the balance y^d B(λy) − P̃(λy) eventually has an interior root in (c/2,3c/2), unique throughout [c/2,3c/2]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-truncation-displacement"),
                DeclarationHandle.Create(Prefix + "higher_gap_root_displacement"),
                H("The signed displacement from the finite truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the same gap-path hypotheses with r ≥ 1, let z eventually be an order-k derivative zero in (0,1−q²) "
                    + "for sampling depths 1, 1−p² and 1−q². Let w eventually be a root of the truncated balance in the closed band. "
                    + "Then (z−λw)/(λNhᵣ) tends to −c Jᵣ₊₂(1)/(2d). "
                    + "At z the exact pole leaves the normalized integral error −Aᵣ/hᵣ at depth 1−z. Both rescaled points approach c, "
                    + "and the limiting secant is 2d c^(d−1). The estimate applies when p/q oscillates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement"))
        ]));
}
