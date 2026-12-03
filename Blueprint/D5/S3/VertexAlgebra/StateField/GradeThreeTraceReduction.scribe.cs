using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class GradeThreeTraceReductionDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction.";

    private static DocumentBlock Result(string id, string selector, string title, string statement,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("grade-three-trace-" + id), DeclarationHandle.Create(Source + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Borcherds reduction of the grade-three two-zero-mode trace",
        H("Borcherds reduction of the grade-three two-zero-mode trace"),
        Blocks(
            Paragraph(Text("Use ordinary modes, with index j denoting the coefficient of z^(-j-1). A weight-h state acts from grade d to grade e by its mode of index h+d-e-1. The grading respects these shifts and has zero negative grades.")),
            Result("zero-mode", "zeroModeTrace", "The grade-three zero-mode trace functional",
                "At fixed weight h, apply mode h−1 to grade-three inputs, retract its outputs onto grade three, and take the trace. This gives a linear functional of the state.",
                DescribeRole.Definition),
            Result("zero-mode-restriction", "zeroModeTrace_eq", "Trace on homogeneous states",
                "For a state of weight h, its mode h−1 preserves grade three. The retraction acts as the identity there, so the functional at weight h agrees with the ordinary trace of the restricted zero mode."),
            Result("finite-range", "finsum_range", "Truncation of a finite-support sum",
                "For any sequence in an additive commutative group that vanishes from index n onward, its finite-support sum equals the sum over 0≤i<n."),
            Result("reduction", "two_zero_mode_trace_grade_three", "Finite trace reduction",
                "Let a have positive integral weight h and b have integral weight k. Assume grade one is zero and grades zero, two and three are finite dimensional. The Borcherds specialization at (h−1, k, −1) gives the sum of grade-three one-point traces of a_(i−1)b for i from zero to h−1, weighted by binomial(h−1, i). The grade-three trace of the ordered product of the two zero modes is this sum minus the two ordered rectangular products traced on grade two and minus their counterparts on grade zero. Negative grades truncate both mode sums. Grade one removes its terms and cyclicity moves the rectangular products to the lower grades."),
            Result("torus", "two_zero_mode_trace_torus", "Coefficientwise ordinary torus trace reduction",
                "Let a and b be homogeneous states of weights h > 0 and k ≥ 0 in a complex state-field vertex algebra with the grading above. Assume both weights are integers and every nonnegative grade is finite dimensional. For each grade N ≥ 0, write T_N(c) for the trace of the ordinary zero mode of c on grade N. The trace of the zero mode of a composed with the zero mode of b on grade N is the sum of binomial(h−1, i) T_N(a_(i−1)b) over 0 ≤ i < h, minus the sum of [binomial(h−1+s, j) − binomial(h−1−s, j)] T_(N−rs)(a_j b) over 1 ≤ s ≤ N, 1 ≤ r ≤ floor(N/s), and 0 ≤ j < h+k. Here the binomials with integer upper argument are generalized binomial coefficients. This repository derivation by lexa-ms uses the ordinary Borcherds iterate and commutator identities and trace cyclicity across grades."))));
}
