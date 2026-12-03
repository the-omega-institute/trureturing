using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenLocalBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local score bounds for twenty-five and twenty-seven shifts", H("Local score bounds for twenty-five and twenty-seven shifts"),
        Blocks(
            Claim("twentyfive_small_occupancy_upper", "Twenty-five shifts on at most 27 occupied sites",
                "Ten sites determine at least 27 differences in a ternary vector space. For an opposite-symmetric set of 25 shifts containing zero, the graph of allowed differences is therefore free of ten-cliques. Turán's bound gives the local triple estimate."),
            Claim("twentyseven_rankFour_residue_upper", "Twenty-seven shifts in a rank-four fiber",
                "There are 81 shifts in the fiber and 54 are omitted. Count the union of two and of three translates to bound each omitted overlap. The resulting expression reduces to the stated residue bound at all occupancies from zero through 81."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
