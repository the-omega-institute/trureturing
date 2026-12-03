using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree;

internal sealed class JohnsonRaviTwentyTwoThreeAxisCompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate compression in the ternary cube", H("Coordinate compression in the ternary cube"),
        Blocks(
            Claim("exists_axis_profile_inputs", "A joint upper bound on the three axial overlaps",
                "Every cube subset admits three decreasing rows of heights between zero and three, with successive rows pointwise dominated by the preceding row. Their total mass is the size of the subset, and their three axis scores simultaneously bound its three overlaps. Compression preserves size and weakly increases every axial overlap. The sum of coordinate representatives strictly decreases whenever a compression changes the set."),
            Claim("ideal_axis_profile", "Checked axis profiles of the small ideals",
                "For a decreasing triple of allowed height rows of total mass at most nine, a profile in the table for that mass pointwise dominates the sorted axis scores. The checker enumerates the allowed height rows and tests the domination inequality."))));

    private static DocumentBlock.Describe Claim(string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create("johnson-ravi-22-23-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
