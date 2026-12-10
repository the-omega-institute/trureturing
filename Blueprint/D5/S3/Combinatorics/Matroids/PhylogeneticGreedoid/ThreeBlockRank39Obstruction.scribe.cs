using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class ThreeBlockRank39ObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction";
    private static readonly LibraryNoteRef LowerBound =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gopiguruswamiyekhanin2018mrlrc");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Capped bases on three blocks of fifteen cannot occur in rank 39 over the field of order 47.",
            "evidence-not-specified-by-formal-manifest"),
        H("The rank-39 obstruction for three capped blocks"),
        Blocks(
            DescribeTheorem("mem_block", "Block membership",
                "A coordinate is in a given block exactly when its first coordinate is that block's index."),
            DescribeTheorem("localIndependentExcept", "Fourteen columns in a block",
                "Assume that independent 39-column selections are exactly those taking at most 14 from each block. After omitting any one column in a block, the remaining 14 extend to a capped 39-column selection and are independent."),
            DescribeTheorem("localRank", "Rank of a block",
                "Under the selection rule, a full block has rank 14. If all 15 columns were independent, they would extend to a basis of the full column span. This would give an independent 39-column selection containing a full block."),
            DescribeTheorem("localRelation", "A local check with full support",
                "Every block has a column relation with a nonzero coefficient at each coordinate. A zero coefficient would give a relation among 14 independent columns."),
            DescribeTheorem("weighted_apply", "Evaluating the local checks",
                "The component in each group is the sum over that group's leaves of the check coefficient times the corresponding coordinate of the vector."),
            DescribeTheorem("correctableErasure", "Erasure correction in the row space",
                "Every erasure of at most six coordinates meeting the three blocks is correctable. Extend it to six coordinates still meeting all blocks. The 39 unerased columns satisfy the cap and are independent, so a vector of the row space vanishing on those coordinates is zero."),
            Paragraph(Text("The three local checks have disjoint supports and are independent. Their common kernel has dimension 42 and contains the 39-dimensional row space. The quotient has dimension three. For each unordered pair of coordinates in a block, take the vector that is zero off the pair and has opposite inverse check coefficients on it. The local check annihilates that vector.")),
            DescribeTheorem("pairClassesIndependent", "Independence within a block",
                "The classes of directions for distinct pairs in one block are independent. The pairs have separating coordinates, and their union fits in an erasure of shape 4 + 1 + 1. A quotient relation would lift to a row-space vector supported on that erasure."),
            DescribeTheorem("tripleClassesIndependent", "Independence across the blocks",
                "Choosing one pair in each block gives three independent quotient classes. The three supports are disjoint and their union is a correctable erasure of shape 2 + 2 + 2."),
            DescribeTheorem("rank39Obstruction", "The capped selections cannot be the bases",
                "Each block has 105 unordered pairs. The incidence theorem in the three-dimensional quotient forces one dependent triple across the blocks. Erasure correction makes every such triple independent. Consequently no 39-row matrix over the field of order 47 has exactly the prescribed independent 39-column selections."))));

    private static DocumentBlock DescribeTheorem(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("three-block-rank39-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LowerBound), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
