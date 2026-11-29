using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class ThreePartnerReadingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a single adjacent change identify an unknown primary factor?",
        H("Determining the base, old depth and remaining exponent"),
        Blocks(
            Paragraph(Text("In the four-coordinate primary carry family, count returning elements with " +
                "three ordered commuting partners, allowing repetitions. The written count splits into " +
                "a low part L and a high part H. An admissible increase of depth t to t+1 multiplies " +
                "the high part by p, giving the ratio (L+pH)/(L+H). Its closed formula is defined " +
                "for every natural base p at least two, including composite bases.")),
            Describe.Lean(DescribeId.Create("three-partner-reading-injective"),
                DeclarationHandle.Create(Module + ".reading_injective"), H("Identification by one ratio"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational reading strictly between p−1 and p determines p. " +
                    "Write A=(p²+p+1)p^(2t), v=p^n, and z=A(v−1)/(A−1), where n is the " +
                    "positive remaining exponent. At fixed p the ratio is an injective fractional " +
                    "linear function of z. Since v<z+1<pv, neighboring powers identify n. " +
                    "For that n, the equation defining z identifies A and hence t. The original " +
                    "exponent is t+n. The group counting interpretation supplies the application " +
                    "at odd prime bases."))))),
        []));
}
