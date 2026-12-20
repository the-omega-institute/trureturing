using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments;

internal sealed class EqualIndegreeParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/sikorakuc2026parity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit parity tournament rules out every smaller positive exponential base in Sikora and Kuc’s Question 9.2(c).",
        H("The optimal exponential base for equal-indegree-parity subsets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tournament-equal-parity-subsets"),
                DeclarationHandle.Create(Prefix + "equalParitySubsets"),
                H("The full powerset count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tournament on Fin N orients edges from smaller to larger for equal label parity and from larger to smaller for unequal label parity. A set is counted when all its vertices have the same parity of induced indegree. The full powerset filter includes the empty set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tournament-equal-parity-fibonacci"),
                DeclarationHandle.Create(Prefix + "fib_sub_one_le_card_equalParitySubsets"),
                H("Fibonacci lower bound at every odd order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each odd natural N the count is at least F(N − 1). For N ≥ 3, the cumulative sums of an odd composition of N − 1 alternate in parity and give an odd-sized regular induced tournament. Consecutive differences recover the composition. At N = 1 the claimed lower bound is F(0) = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tournament-equal-parity-optimal-base"),
                DeclarationHandle.Create(Prefix + "exists_odd_card_equalParitySubsets_gt_mul_pow"),
                H("Sikora and Kuc Question 9.2(c) proved"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every real base b with 0 < b < φ and every real C, there exists an odd natural N ≥ 3 at which this explicit tournament has more than C bᴺ counted subsets. Corollary 1.2 of Sikora and Kuc, arXiv:2612.14000v1, gives the universal upper bound 2φᴺ − 1. Together these bounds answer Question 9.2(c) affirmatively."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sikora-kuc-tournament-indegree-parity"),
                    ResolutionKind.Proved))),
        []));
}
