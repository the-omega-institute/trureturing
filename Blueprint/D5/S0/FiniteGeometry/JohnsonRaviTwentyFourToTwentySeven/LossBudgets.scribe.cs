using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenLossBudgetsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional loss budgets for greedy opposite pairs", H("Directional loss budgets for greedy opposite pairs"),
        Blocks(
            Claim("budget25", "The loss budget from deleting one pair at 25 shifts",
                "Delete a pair and apply the exact 23-shift bound. In a strict violation this caps each of the twelve pair losses and constrains their sum, including the contribution of the deleted pair."),
            Claim("select_four25", "Four independent directions with joint loss at most 27",
                "The greedy losses are ordered. Bounds on the cardinality of rank-one, rank-two and rank-three subspaces bound where each new independent direction can first occur. The deletion budget then bounds the sum of four selected losses."),
            Claim("select_five27", "Five independent directions with joint loss at most 42",
                "At 27 shifts, deleting three pairs and applying the 21-shift bound constrains their joint loss. The rank of the chosen shifts provides five independent directions when their span has rank at least five, and the ordered budget bounds their joint loss."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
