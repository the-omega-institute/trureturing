using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.FuzzyMetric;

internal sealed class NonCauchyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A non-Cauchy strict fuzzy contraction for every continuous t-norm",
        H("A non-Cauchy strict fuzzy contraction for every continuous t-norm"),
        Blocks(
            Paragraph(Text("Xu, Ji and Qiu supply the natural-number model in Definition 3.1 "
                + "of arXiv:2609.03372v1. At positive time t, mu is the absolute difference of "
                + "the indices divided by 2 to the power t minus one, minus the smaller index. "
                + "The value q is zero on the diagonal and 2 to the power mu minus t off the "
                + "diagonal. Similarity is the reciprocal of one plus q.")),
            Describe.Lean(
                DescribeId.Create("non-cauchy-problem-three"),
                DeclarationHandle.Create("D5/S3/Topology/FuzzyMetric/NonCauchy.problem3"),
                H("The natural-number witness for all continuous t-norms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every continuous t-norm on the closed unit interval, "
                        + "this similarity is a George–Veeramani fuzzy metric. The identity "
                        + "sequence is strictly fuzzy-contractive with the admissible control "
                        + "u mapped to 2u/(1+u). The shift equation holds with equality for "
                        + "every index pair and every positive real time. At time one the "
                        + "indices N and 2N+1 have similarity one half for every N, so the "
                        + "sequence fails the Cauchy bound for epsilon one half.")),
                    Paragraph(Text("The minimum triangle and contracting sequence are from "
                        + "Theorems 3.2 and 3.6 of Xu, Ji and Qiu. The triangle proof composes "
                        + "two directed bounds for shifted indices after increasing the common "
                        + "shift to the larger of the two initial mu values. The additional "
                        + "deduction is that monotonicity and the neutral element bound each "
                        + "t-norm by minimum. This gives the variable-time triangle for every "
                        + "continuous t-norm, including product and Łukasiewicz."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("xu-ji-qiu-2026-fuzzy-metric-problem-3"),
                    ResolutionKind.Proved)))));
}
