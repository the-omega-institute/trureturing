using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101MinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum insertion for 1121 avoidance",
        H("Minimum insertion for 1121 avoidance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("count1121-recurrence"),
                DeclarationHandle.Create(Module + ".count1121_recurrence"),
                H("The 1121 recurrence at fixed grade"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("At output length n + 2 and exact maximum k + 1, deleting the minimum removes a positive number s of positions and leaves a prefix avoider at exact maximum k. The fiber above a length p prefix is the disjoint sum of multisets of orders zero through min(s, 2), using the minimum-insertion equivalence for the split (2, 1).")),
                    Paragraph(Text("The size of this fiber is p + 1 when s = 1. For s ≥ 2 it is p + 1 plus binomial(p + 1, 2). Subtracting consecutive length sums gives the three recurrence terms. Song §5 and the prior ordinary-word insertion analysis concern the same structural constraint on the minimum block."))),
                DescribeRole.Theorem))));
}
