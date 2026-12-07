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
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
