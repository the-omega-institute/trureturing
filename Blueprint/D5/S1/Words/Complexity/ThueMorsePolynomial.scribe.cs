using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Complexity;

internal sealed class ThueMorsePolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Complexity/ThueMorsePolynomial.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A polynomial lower bound for the period-set complexity of the Thue-Morse word.",
        H("Five distinct lifts after nine substitutions"),
        Blocks(
            Describe.Lean(DescribeId.Create("period-set-polynomial"),
                DeclarationHandle.Create(Prefix + "period_set_polynomial"),
                H("A uniform lower bound at all lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every length n greater than 512 to the power k, at least 5 to the power k distinct sets of proper positive periods occur among the length-n factors. The bound includes factors at every natural starting index.")),
                    Paragraph(Text("Separate the factors by whether their endpoints agree. For unequal endpoints keep the count at n. For equal endpoints keep the larger count at n and n + 1. At a positive shift both endpoint types occur, which gives the base case.")),
                    Paragraph(Text("Write n minus one as 512 times d plus a remainder. Expand a parent factor by nine substitutions and choose a start within its first block. Periods divisible by 512 recover the parent periods through d. If the chosen start carries the final letter into another block, the endpoint type determines the last possible parent period.")),
                    Paragraph(Text("For each remainder and target type a finite certificate gives five starts for one fixed parent length and one fixed output length. For each pair of starts, a prefix and suffix comparison confined to their outer blocks distinguishes the resulting period sets. The certificates also check the endpoint bits and carries, so every induction step multiplies the count by at least five."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Words/Complexity/ThueMorsePeriodSets")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Words/ThueMorseDyadic"))]));
}
