using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBlochNoncentralDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered quaternion filter rotates an arbitrary admissible Bloch input before the outgoing filter.",
        H("Normalize an ordered quaternion filter away from the center"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("outgoing-trace-deficit-margin"),
                DeclarationHandle.Create(Owner + ".outgoing_trace_gt_deficit_product_sq_div_sixteen"),
                H("Positive raw trace from two filter deficits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let w₁ and w₂ be real quaternions with w₁.re = w₂.re = 0 and squared norms " +
                        "strictly below one. Take x in the closed Bloch ball, so ‖x‖ ≤ 1. Set " +
                        "dᵢ = 1 − normSq(wᵢ), g = spinFilter(w₁) spinFilter(w₂) with w₂ acting first, " +
                        "and T = Re tr(g blochMatrix(1,x) gᴴ). The input matrix has trace one. " +
                        "The trace T is taken before normalization. Then 0 < (d₁d₂)²/16 < T.")),
                    Paragraph(Text(
                        "Write c = 1 − w₁w₂ and s = w₁+w₂. The squared-norm balance in " +
                        "QuaternionBoostFactor gives ‖c‖² − ‖s‖² = d₁d₂, and ‖c‖+‖s‖ < 4. " +
                        "The raw trace identity and the closed-ball bound give " +
                        "T ≥ (‖c‖−‖s‖)² > (d₁d₂)²/16. The strict inequality comes from ‖c‖+‖s‖ < 4.")),
                    Paragraph(Text(
                        "Weakening either filter bound to ≤ 1 permits T = 0. " +
                        "With k the third quaternion unit and x = (0,0,−1), the pairs " +
                        "(k,k/2) and (k/2,k) both give T = 0. In each pair the other filter has deficit 3/4." +
                        " Holding that deficit fixed and taking the first or second filter toward k " +
                        "from the interior also drives T to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-pair-trace-minimum"),
                DeclarationHandle.Create(Owner + ".fixed_pair_trace_isLeast_and_eq"),
                H("Minimum raw trace for a fixed ordered pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix strict pure imaginary filters w₁ and w₂, with w₂ acting first. " +
                        "Write c = 1 − w₁w₂, s = w₁ + w₂ and m = s c⁻¹. Then the least real output " +
                        "trace before normalization over inputs in the closed unit Bloch ball is " +
                        "(‖c‖ − ‖s‖)². The least trace is attained. An input x attains it precisely " +
                        "if s = 0, or if ‖x‖ = 1 and xyz(m) = −‖m‖ rotate(c,x).")),
                    Paragraph(Text(
                        "Quaternion conjugation preserves input norm. After the rotation, " +
                        "the trace denominator has one linear term in the rotated input. " +
                        "The Cauchy–Schwarz inequality gives the least value in the direction " +
                        "opposite to the outgoing axis. Applying the inverse rotation realizes it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-pair-trace-axis-cases"),
                DeclarationHandle.Create(Owner + ".fixed_pair_axis_cases"),
                H("All minimizing inputs and the zero axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With the same strict ordered pair, the outgoing axis xyz(m) vanishes " +
                        "exactly when s = 0. In that case every input in the closed ball attains " +
                        "the minimum. If s ≠ 0, the unique minimizing input is the inverse rotation " +
                        "of (−‖m‖)⁻¹ xyz(m), which has unit norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("aligned-equal-radius-secant"),
                DeclarationHandle.Create(Owner + ".aligned_equal_radius_secant"),
                H("Sharp Euclidean secant constant at a common radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a unit Bloch axis e and strict aligned filter coefficients a and b in [0,1). " +
                        "Apply the factor with coefficient b first, then a, and divide by the real output trace. " +
                        "Set t = (a+b)/(1+ab), κ = 2t/(1+t²), and h = (1−t²)/(1+t²). " +
                        "On the sphere of radius A with 0 < A ≤ 1 the least nonnegative Euclidean " +
                        "secant constant is h/(1−κA). At A = 0 the least constant is zero.")),
                    Paragraph(Text(
                        "For κ > 0 every distinct chord has a ratio strictly below the least constant. " +
                        "Equal-latitude meridian chords approach the point opposite e and their ratios " +
                        "tend to the stated constant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("outgoing-on-input"),
                DeclarationHandle.Create(Owner + ".outgoing_on_input"),
                H("Normalized ordered action with a positive trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take pure imaginary real quaternions w₁ and w₂, and a Bloch vector x in the closed ball. " +
                        "Let c = 1 − w₁w₂ be nonzero. Assume that the real trace of the congruence by " +
                        "the ordered product spinFilter(w₁) spinFilter(w₂) is positive. " +
                        "Write m = (w₁+w₂)c⁻¹ and let z be the coordinates of c x c⁻¹. " +
                        "Here the input x in the quaternion product denotes its pure imaginary representative.")),
                    Paragraph(Text(
                        "With u = xyz(m), the normalized output is the vector " +
                        "(1 − ‖u‖²)z + 2(1 + ⟨u,z⟩)u divided by 1 + ‖u‖² + 2⟨u,z⟩. " +
                        "The proof derives the raw matrix congruence and uses the real trace " +
                        "to justify the division. With both filter squared norms strictly below one, " +
                        "ordered_polar_factor supplies c ≠ 0 and the raw trace margin above supplies " +
                        "T > 0. The frozen Bloch-ball theorem also gives T > 0 on the closed ball " +
                        "once the filter product is known to be invertible. The margin gives an explicit lower bound " +
                        "in terms of the two deficits. At x = 0 the normalized formula agrees with outgoing_center."))),
                DescribeRole.Theorem))));
}
