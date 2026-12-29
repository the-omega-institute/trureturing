using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherOverlapCutCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two restrictions on three increasing cuts give the overlap counts for the decreasing triple and quadruple tests.",
        H("Counting overlap cut triples"),
        Blocks(
            Node("archer-overlap-cut-counts-triple", "Increasing cut triple", "CutTriple",
                "A cut triple is an order embedding from the three-element chain into the chain of n zero-based labels.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-cut", "Positive cut value", "cut",
                "Add one to an embedding entry to read its cut as a value between one and n.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-survives-three", "Cuts that survive the triple test", "SurvivesThree",
                "The final cut is n and the second cut is one greater than the first.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-ends-below", "Cuts ending below n", "EndsBelow",
                "The final positive cut is strictly below n, so all three positive cuts lie between one and n - 1.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-gap", "A gap between cuts", "HasGap",
                "At least one pair of neighboring cuts differs by more than one.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-contains-four", "Cuts that meet the quadruple test", "ContainsFour",
                "The final cut is strictly below n and there is a gap between neighboring cuts.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-consecutive", "Consecutive cuts", "Consecutive",
                "Each cut after the first is one greater than its predecessor.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-survives-three-equiv", "Indexing the triples that survive", "survivesThreeEquiv",
                "The first zero-based entry gives a bijection with the chain of size n - 2. The second entry is one greater and the final entry is n - 1.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-ends-below-equiv", "Removing the largest possible cut", "endsBelowEquiv",
                "Triples whose final positive cut is below n correspond bijectively to all triples for size n - 1. The embedding entries keep the same values in the smaller target chain.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-contains-four-equiv", "Nonconsecutive triples below n", "containsFourEquiv",
                "Triples that satisfy the quadruple test correspond bijectively to nonconsecutive triples for size n - 1. In the smaller chain, a gap is equivalent to failure of consecutiveness.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-consecutive-below-equiv", "Indexing consecutive triples below n", "consecutiveBelowEquiv",
                "The first zero-based entry of a consecutive triple for size n - 1 gives a bijection with the chain of size n - 3. This entry determines the other two by successive increments.", DescribeRole.Definition),
            Node("archer-overlap-cut-counts-card-survives-three", "Number of triples that survive", "card_survivesThree",
                "For every natural n there are n - 2 triples whose final cut is n and whose second cut is one greater than the first. This uses natural-number subtraction.", DescribeRole.Theorem),
            Node("archer-overlap-cut-counts-card-contains-four", "Number of triples that meet the quadruple test", "card_containsFour",
                "For every natural n the count is C(n - 1, 3) - (n - 3). An increasing triple in the smaller chain is a three-element subset, and n - 3 such subsets are consecutive. Subtraction is in the natural numbers.", DescribeRole.Theorem),
            Node("archer-overlap-cut-counts-transfer-survives-three", "Transfer of the triple count", "transfer_survivesThree",
                "Given a bijection from cut triples to a type and a predicate on that type, assume the predicate holds on the image of a triple exactly when that triple survives. Then exactly n - 2 elements satisfy the predicate.", DescribeRole.Theorem),
            Node("archer-overlap-cut-counts-transfer-contains-four", "Transfer of the quadruple count", "transfer_containsFour",
                "Given a bijection from cut triples to a type and a predicate on that type, assume the predicate holds on the image of a triple exactly when that triple ends below n and has a gap. Then C(n - 1, 3) - (n - 3) elements satisfy the predicate.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
