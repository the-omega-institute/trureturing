using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Observation;

internal sealed class UnsignedDistanceScanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eighteen unsigned distance sums recover an alternating integer progression.",
        H("Unsigned Distance Scans"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unsigned-distance-scan-recovery"),
                DeclarationHandle.Create("D5/S0/Observation/UnsignedDistanceScan.recovery"),
                H("Recovery at a fixed prime"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a prime p. A row has one signed unit or occupies every position "
                        + "of one residue class in slots 0 through 17. At slot k the sign is "
                        + "positive for even k and negative for odd k. Starting at the last "
                        + "occupied slot with magnitude one, magnitudes grow backwards by "
                        + "a fixed positive power of p. Each observation is the absolute value "
                        + "of the sum of coefficients weighted by distance to that slot.")),
                    Paragraph(Text(
                        "Choose a power of p greater than 34. For the small ratios, kernel "
                        + "evaluation distinguishes the candidate triples using slots 0, 6 "
                        + "and 13 and excludes every folded singleton signature. A large "
                        + "ratio leaves only the last occupied slot visible modulo the chosen "
                        + "power. This identifies its index and fixes all other scan signs.")),
                    Paragraph(Text(
                        "The centered second difference gives twice the coefficient. The "
                        + "known final coefficient supplies the missing scan value, including "
                        + "at either boundary by linear extension. All coefficients therefore "
                        + "agree for two rows in this family with equal unsigned observations."))),
                DescribeRole.Theorem))));
}
