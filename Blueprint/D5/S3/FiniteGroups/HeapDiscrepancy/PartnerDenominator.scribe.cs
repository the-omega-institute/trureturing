using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class PartnerDenominatorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What does the denominator of an adjacent return ratio tell us?",
        H("Recovering an exponent bound after cancellation"),
        Blocks(
            Paragraph(Text("Raise the initial carry depth t by one at a primary factor. " +
                "Write p for the base and n for the positive distance to the exponent. " +
                "The rational excess is the ratio of the one-partner counts minus one. " +
                "The arithmetic statements apply to every integer base at least two.")),
            Describe.Lean(DescribeId.Create("exact-reduced-denominator"),
                DeclarationHandle.Create(Module + ".den_formula"),
                H("The factor that cancels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put a = pⁿ − 1 and b = p + (p − 1)t. The raw numerator is " +
                    "(p − 1)a and the raw denominator is b + (b + 1)a. The latter is coprime " +
                    "to p − 1, and reducing it modulo a leaves b. The canceled factor is gcd(a,b).")))),
            Describe.Lean(DescribeId.Create("base-power-denominator-bound"),
                DeclarationHandle.Create(Module + ".base_power_lt_den"),
                H("A measured denominator bounds the distance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The canceled factor is at most b. At positive distance, " +
                    "the raw denominator is strictly larger than b times pⁿ. Consequently " +
                    "the reduced denominator still exceeds pⁿ, regardless of the starting depth. " +
                    "For p = 5, n = 3 and t = 0 the excess is 496/749 and 125 is below 749."))))),
        []));
}
