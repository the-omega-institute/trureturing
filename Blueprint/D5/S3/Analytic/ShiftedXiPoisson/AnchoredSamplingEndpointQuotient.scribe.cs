using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingEndpointQuotientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp endpoint quadratic cost gap",
        H("A unique minimizing ratio for the endpoint quotient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-gap-quotient-unique"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.endpoint_gap_quotient_unique"),
                H("Strict convexity and attainment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the original three readings with common absolute tolerance and "
                        + "multiplicity cap three at t = y = 1, write C(1,r,1) = 6F(r) + 1/2 "
                        + "and let a be the original cost-minimizing inner ratio. Divide F(r) − F(a) "
                        + "by (r − a)² and extend the quotient at a by F″(a)/2. Its strict convexity "
                        + "on (0,1) implies uniqueness of its attained minimum, at a ratio b < 1491/2116 < a. The attained value k belongs to [64,69). Hence C(1,r,1) ≥ C(1,a,1) + 6k(r − a)² on (0,1).")),
                    Paragraph(Text(
                        "The integral Taylor remainder represents the quotient as the integral "
                        + "∫₀¹ (1 − s)F″((1 − s)a + sr) ds. The weight has total mass 1/2. A sum of squares proves the mixed fourth derivative term nonnegative after clearing positive factors. "
                        + "The remaining reciprocal terms have strictly positive fourth derivatives, so F⁽⁴⁾ > 0. "
                        + "This gives strict convexity of the quotient.")),
                    Paragraph(Text(
                        "The derivative signs at v = 1491/2116 put v below a and bound the "
                        + "curvature by more than 138 at and to the right of v. The strict comparison at "
                        + "coefficient 69 gives a nonempty sublevel, contained in a compact "
                        + "subinterval by the reciprocal terms at both ends. The resulting "
                        + "minimum characterizes the coefficient at t = y = 1. The exact value "
                        + "and comparison with smaller scales remain open."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scale-gap-quotient-unique"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.scale_gap_quotient_unique"),
                H("A unique minimizing ratio at every positive scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every 0 < t ≤ 1, keep the original three readings with common "
                        + "absolute tolerance and multiplicity cap three. Let a be the unique "
                        + "minimizing inner ratio and Fₜ the normalized cost at outer ratio one. "
                        + "The quotient (Fₜ(r) − Fₜ(a))/(r − a)², extended by Fₜ″(a)/2 at a, "
                        + "is strictly convex on (0,1) and attains its minimum there at a unique ratio.")),
                    Paragraph(Text(
                        "A sum of squares preserves the sign of the fourth derivative of the "
                        + "positive affine reciprocal powers in Fₜ. The reciprocal square makes "
                        + "the sign strict. The stationary Taylor integral transfers the curvature "
                        + "to the quotient, and reciprocal growth at both ends gives compact "
                        + "sublevels. Comparing the minima across scales remains open."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scale-gap-quotient-minimizer-left"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.scale_gap_quotient_minimizer_left"),
                H("The quotient minimum lies before the cost optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the same three-reading design at every scale 0 < t ≤ 1, the extended "
                        + "quadratic-gap quotient at the cost-optimal inner ratio aₜ is strictly "
                        + "increasing on [2/3,1). It attains its minimum on (0,1), and every "
                        + "minimizing ratio lies strictly below aₜ.")),
                    Paragraph(Text(
                        "At r = 2/3 the third derivative of the normalized cost has positive sign. "
                        + "After setting s = √(1−2t/3), the sign comes from a polynomial bounded "
                        + "below by 21(4/7)⁴ − 9/7 > 0 on 4/7 ≤ s ≤ 1. The positive fourth derivative "
                        + "propagates the third-derivative sign to the right. For aₜ > 2/3, the "
                        + "stationary Taylor integral transfers increasing curvature to the "
                        + "quotient on [2/3,1). This leaves the ordering of the minimum values "
                        + "across scales open."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scale-optimizer-paths-at-one"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.scale_optimizer_paths_at_one"),
                H("Both optimizing ratios extend smoothly through unit scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a(t) minimize the normalized cost F(t,r) and let b(t) minimize its "
                        + "extended quadratic-gap quotient about a(t), for 0 < t ≤ 1. Both paths "
                        + "extend as C¹ functions through t = 1 and agree with the original "
                        + "optimizers for admissible t near 1. The cost optimizer has derivative "
                        + "a′(1) = −Fᵣₜ(1,a(1))/Fᵣᵣ(1,a(1)).")),
                    Paragraph(Text(
                        "Stationarity gives Fᵣ(t,a) = 0 and "
                        + "Fᵣ(t,b)(b−a) − 2(F(t,b)−F(t,a)) = 0. At unit scale, the diagonal "
                        + "quotient value bounds Fᵣᵣ(1,a)/2 below by the minimum k(1) ≥ 64. "
                        + "Rational brackets for the unit-scale optimizers give Fᵣᵣ(1,b) > 138. "
                        + "Since k(1) < 69 and b(1) < a(1), the derivative of the second "
                        + "stationary equation with respect to b is nonzero. The implicit "
                        + "function theorem gives the local solutions. Strict convexity "
                        + "identifies them with the minimizing ratios on the admissible side.")),
                    Paragraph(Text(
                        "The extension concerns the optimizing ratios near unit scale. The "
                        + "sign of the derivative of the sharp coefficient and its ordering "
                        + "throughout the scale interval remain open here."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
