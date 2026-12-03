using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenOddUpperBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Upper bounds at twenty-five and twenty-seven shifts", H("Upper bounds at twenty-five and twenty-seven shifts"),
        Blocks(
            Claim("majority_stable", "Invariance of majority rounding",
                "Majority rounding is invariant under shifts in the rounding subspace. A shift in that subspace leaves each coset and its occupancy unchanged."),
            Claim("upper25", "The 25-shift upper bound",
                "A greedy shift set contains zero and twelve opposite pairs. Rank three gives fibers of at most 27 sites. In rank four, choose four independent directions within the loss budget and apply the small-set bound to the minority in each fiber. In rank at least five, majority rounding leaves two small error sets. Its loss decomposition and residue subadditivity bound the full score."),
            Claim("upper27", "The 27-shift upper bound",
                "Rank three uses the square bound in each cube. Rank four counts the omitted shifts in each 81-site fiber. At rank at least five, the 21-shift bound after deletion of three pairs supplies the budget for majority rounding. The two resulting error sets satisfy the square score bound."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
