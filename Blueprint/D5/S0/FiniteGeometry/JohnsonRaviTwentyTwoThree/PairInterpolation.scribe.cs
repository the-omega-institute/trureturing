using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree;

internal sealed class JohnsonRaviTwentyTwoThreePairInterpolationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite-pair interpolation for the shift maximum", H("Opposite-pair interpolation for the shift maximum"),
        Blocks(
            Claim("directional_cap", "Loss of a direction in a strict violation",
                "In dimension n ≥ 4 with occupancy below 3^n, take a greedy 11-pair set whose score strictly exceeds the proposed 23-shift maximum. "
                + "Its score plus the proposed deficit is at least 23 times the occupancy plus two because both deficits are even. "
                + "Deleting an opposite pair and applying the 21-shift bound gives loss + 1 ≤ min(cyclic distance of the occupancy modulo 27, 9) for every selected shift."),
            Claim("result_twentytwo_of_twentythree_upper", "The twenty-two-shift maximum from the odd bounds",
                "Fix n ≥ 4 and t < 3^n. Assume every pair with 23 shifts and occupancy t scores at most the proposed 23-shift value. "
                + "At fixed B the greedy choices give nested maximizing sets of sizes 21, 22 and 23, including ties. Interpolating the two odd bounds gives the upper bound at 22. "
                + "The initial-cube construction gives independent attainment, so the proposed 22-shift value is the greatest attainable score at occupancy t."))));

    private static DocumentBlock.Describe Claim(string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create("johnson-ravi-22-23-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
