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
                        + "on (0,1) implies uniqueness of its attained minimum, at a ratio b < 1491/2116 < a. The attained value belongs to [64,69).")),
                    Paragraph(Text(
                        "The integral Taylor remainder represents the quotient as the integral "
                        + "∫₀¹ (1 − s)F″((1 − s)a + sr) ds. The weight has total mass 1/2. Strict positivity "
                        + "of F⁽⁴⁾ follows by writing the mixed derivative polynomial as a sum of "
                        + "squares after multiplying by positive reciprocal factors. "
                        + "This gives strict convexity of the quotient.")),
                    Paragraph(Text(
                        "The derivative signs at v = 1491/2116 put v below a and bound the "
                        + "curvature by more than 138 at and to the right of v. The strict comparison at "
                        + "coefficient 69 gives a nonempty sublevel, contained in a compact "
                        + "subinterval by the reciprocal terms at both ends. The resulting "
                        + "minimum characterizes the coefficient at t = y = 1. The exact value "
                        + "and comparison with smaller scales remain open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
