using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class FirstDepthRatioDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a single rational reading identify both the changed base and its exponent?",
        H("Recovering a base and exponent from a carry reading"),
        Blocks(
            Paragraph(Text("When one carry depth rises from zero to one at base p and exponent k, " +
                "its one-partner ratio has numerator p times (2 p^k minus one) and denominator " +
                "(p plus one) times p^k minus one. At base five and exponent three this gives 1245/749.")),
            Describe.Lean(DescribeId.Create("first-depth-ratio-injective"),
                DeclarationHandle.Create(Module + ".reading_injective"), H("Unique recovery from the ratio"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each integer base is at least two and each exponent is positive. " +
                    "The numerator and denominator are coprime, so equal ratios give equal numerators " +
                    "and denominators. These two integers fix the sum and product of p plus one and " +
                    "twice p^k. The smaller root identifies p and the larger identifies its power."))))),
        []));
}
