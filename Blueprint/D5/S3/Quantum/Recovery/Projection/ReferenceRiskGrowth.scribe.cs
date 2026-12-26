using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class ReferenceRiskGrowthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact processed-reference risk growth for integer incidence recovery",
        H("Exact processed-reference risk growth"), Blocks(
            Describe.Lean(DescribeId.Create("denom-compare"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth.denom_compare"),
                H("Exact positive physical reference denominator and scaled comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a positive branching destination and positive processed dimension k at most L, the literal own-Schmidt or cross-depolarized denominator at dimension k is positive, the denominator at L is no smaller, and its k-scaled value is at most the L-scaled old denominator. This previously private theorem is exposed without changing its mathematical statement or proof, for direct reuse in the actual mixed-rank route refund."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-reference-route-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth.actual_reference_route_transfer"),
                H("Monotone actual route tests and sharp scaled transfer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual heterogeneous multiplicity denominators are n min(n,k) for the same-label Schmidt route and nk for a cross route into multiplicity n. Increasing the reference dimension from k to L weakens every score coefficient by at most the factor k/L. The full protected probability cone transfers the same decoder route at those exact risk bounds, with no restriction on adversary support. Passing to the attained arbitrary-CPTP optimum is separately established in the written branching reduction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-single-incidence-scaled-sharp"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth.actual_single_incidence_scaled_sharp"),
                H("Actual forced single-incidence channel attains scaled comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One positive private multiplicity and a forced unit route give exactly the actual threshold 1−1/(nk) when the processed dimension k does not exceed n. Both reference dimensions realize equality in the scaled comparison, so its uniform factor is sharp."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-reference-dual-growth"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth.actual_reference_dual_growth"),
                H("Finite actual dual tests certify quantitative reference-risk increase"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite mixture of actual row probability tests, expected route coefficients and dominating source multipliers give a lower certificate at the first dimension. The own coefficient equalities and literal singleton tests at the larger dimension force the additional weighted own-denominator degradation. The resulting stronger lower bound is derived from the actual route budgets and exact finite score exchange. Existence of an optimal dual mixture, the structural active-subsystem plateau classification, terminal Perron saturation threshold and arbitrary plateau examples remain separately proved written mathematics."))), DescribeRole.Theorem))));
}
