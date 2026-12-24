using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class RationalCriticalTraceObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational middle-to-outer half-angle ratios cannot realize the critical trace discriminant.",
        H("Rational exclusion of critical local-right trace coincidences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-discriminant"),
                DeclarationHandle.Create(Module + ".critical_discriminant_ne_zero"),
                H("Nonvanishing of the rational critical discriminant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive rational ratios A and B with sum below one, vanishing of "
                    + "the discriminant yields a rational point on a cubic curve. Its rational substitution gives "
                    + "a right triangle of area one. The proof establishes the square-area contradiction by clearing "
                    + "denominators, reducing to primitive integer Pythagorean triples, and infinite descent "
                    + "on the positive integer hypotenuse."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("square-discriminant-gap"),
                DeclarationHandle.Create(Module + ".square_discriminant_separation"),
                H("Positive square discriminant and denominator separation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the discriminant is a rational square it is strictly positive. "
                    + "Clearing the two ratio denominators produces a positive integer, so the magnitude of "
                    + "its rational square root is bounded below by the reciprocal product of the reduced denominators."))),
                DescribeRole.Theorem))));
}
