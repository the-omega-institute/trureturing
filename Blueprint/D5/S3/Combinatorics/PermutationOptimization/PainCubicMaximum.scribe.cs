using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PermutationOptimization;

internal sealed class PainCubicMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PermutationOptimization/PainCubicMaximum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/pain2026cubicmaximum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The maximum signed cubic displacement on a finite symmetric group.",
        H("Pain’s cubic permutation maximum"),
        Blocks(
            Describe.Lean(DescribeId.Create("cubic-permutation-score"),
                DeclarationHandle.Create(Prefix + "score"), H("Cubic displacement"),
                StatementSource.FromLean(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The score is the sum of the cubes of row index minus image index. Passing "
                    + "from the published one-based indices to Fin n subtracts one from both indices "
                    + "and preserves each signed difference."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cubic-shift-reverse"),
                DeclarationHandle.Create(Prefix + "IsShiftReverse"), H("The shift and reverse family"),
                StatementSource.FromLean(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In one-line notation the images are s+1 through n in increasing order, "
                    + "followed by s through 1 in decreasing order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cubic-permutation-maximum"),
                DeclarationHandle.Create(Prefix + "result"), H("Attainment and structure"),
                StatementSource.FromLean(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For n at least two, a member of Pain’s family with 1 ≤ s ≤ floor(n/2) "
                        + "attains the global maximum. Every maximizer for n at least three "
                        + "belongs to the family and satisfies 3s ≤ n+1. At n=1 the only score is zero.")),
                    Paragraph(Text(
                        "For rows i<j with images a and b, the gain from swapping the images is "
                        + "3(j−i)(b−a)(i+j−a−b). At a maximum this gain is nonpositive. The resulting "
                        + "pair inequalities force the least remaining image to occur at an endpoint "
                        + "of the remaining interval of rows.")),
                    Paragraph(Text(
                        "A right deletion at offset h needs at least 2h+2 remaining rows. "
                        + "If a left deletion immediately preceded it, the pair inequality comparing "
                        + "that left row with the current right row would give at most 2h+1. "
                        + "The right deletions therefore form an initial segment. The final one "
                        + "gives the bound 3s ≤ n+1. The s=1 permutation has positive score when "
                        + "n is at least three, which excludes the identity. For n=2 the "
                        + "transposition and identity both score zero."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("pain-2026-cubic-permutation-maximum"), ResolutionKind.Proved)))));
}
