using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.SemiBaxter;

internal sealed class SemiBaxterEquinumerosityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beatonbritt2026poweredcatalan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two literal vincular patterns have equal avoidance counts at every size.",
        H("The 14-2-3 and 2-14-3 avoidance counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("composition-level"),
                DeclarationHandle.Create(Prefix + "level_eq"),
                H("The ordered-block distribution of avoiders"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Cut an avoider at its right-to-left maxima and count the active entries in each block. The front gap prepends 1. Inserting after active entry j before the end of block i gives first block i+j, residual block b_i-j and the later blocks. Inserting after the block end gives first block i+1 and the later blocks.")),
                    Paragraph(Text("Each gap contributes one term, including gaps whose children have the same block sizes. This agrees with the suffix-cut transition on the entire level."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("beaton-britt-semi-baxter"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Baxter–Shattuck Conjecture 22(2)"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Baxter–Shattuck Conjecture 22(2), §6, p. 19 of arXiv:1309.7111v2, states 14-2-3 ≡ 2-14-3. This is the cross-pair comparison in Beaton–Britt Conjecture 6.1(1), §6.2, p. 18 of arXiv:2612.16039v1.")),
                    Paragraph(Text("For every n including zero, the number of permutations of 1 through n that avoid 14-2-3 equals the number that avoid 2-14-3.")),
                    Paragraph(Text("The insertion proof counts 14-2-3 avoiders by the semi-Baxter rule. The same count follows for 210-avoiding weak ascent sequences from their root and descendant counts. The existing WeakAscent equinumerosity theorem transports this count to 2-41-3, and the adjacent-swap equivalence transports it to 2-14-3."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("beaton-britt-semi-baxter-wilf-equivalence"), ResolutionKind.Proved))),
        []));
}
