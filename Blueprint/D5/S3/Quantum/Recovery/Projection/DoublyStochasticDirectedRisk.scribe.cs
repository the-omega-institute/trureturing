using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class DoublyStochasticDirectedRiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact quantum recovery risk for doubly stochastic directed routes",
        H("Exact asymmetric fixed-route incidence recovery"), Blocks(
            Describe.Lean(DescribeId.Create("score-denom"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.score_denom"),
                H("Actual probability denominator sum equals the bilinear row return"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing protected denominator-sum identity converts the literal row denominators of an arbitrary probability test into its bilinear return plus loss parameter. Exposed unchanged for the cycle-redirection consumer, which evaluates the old gate at the new reciprocal partner."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reciprocal-row"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.reciprocal_row"),
                H("Existing exact reciprocal conversion to the full probability row gate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This existing frozen weighted Cauchy conversion is exposed for the stationary weighted directed-route consumer. A positive row denominator and a nonnegative reciprocal sum bounded by one imply the full actual rowProbability gate for arbitrary source and destination probabilities. The original statement and proof are unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-mass"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.singleton_mass"),
                H("Existing exact mass of a supported singleton probability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A probability vector supported on the actual singleton label has unit mass at that label and zero mass at every other label. This already frozen proof is exposed for the heterogeneous shared/private incidence consumer; the original statement and proof remain unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-directed-shared-threshold"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_shared_threshold"),
                H("Sharp full probability cone of a doubly stochastic directed shared row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual protected rowProbability tests for B=(I+S)/4 and arbitrary nonnegative doubly stochastic S hold exactly at and above 1−1/(2m), with no constraint on test support or S symmetry. The proof uses contraction of the centered second moment and a pointwise reciprocal identity, followed by weighted Cauchy on the full two-test probability cone. Uniform test weights are the exact lower witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-directed-incidence-risk"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_incidence_risk"),
                H("Actual compatible shared-plus-private integer incidence route"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal physical unit-multiplicity incidence has one shared row on all labels and one private singleton per label. Its prescribed nonnegative directed shared route and half-mass private own route have exact unit source budgets, and the full protected processed-dimension-one referenceTests threshold is sharp. The written all-CPTP reduction attaches this to fixed-decoder trace-distance risk. This does not optimize over alternate decoder routes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-directed-geometric-relaxation-failure"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_geometric_relaxation_failure"),
                H("Geometric symmetric relaxation strictly fails on every nonsymmetric directed kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every nonsymmetric doubly stochastic S, the preceding actual compatible referenceTests hold at the sharp risk, yet the symmetric pair-geometric copositive relaxation fails on a uniform test. The strict loss follows from pairwise arithmetic-geometric mean and the exact total shared coefficient mass. This separates genuinely directed higher-label recovery cones from the simpler symmetric geometric gate. Full bipartite strongly connected component classification of equality and the complete physical channel assembly remain written mathematics."))), DescribeRole.Theorem))));
}
