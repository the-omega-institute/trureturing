using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class StrictPermutationMajorityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutation/StrictPermutationMajority.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict pointwise majorities of distinct permutations define a unique permutation and impose a bound on aggregate agreement.",
        H("Strict pointwise majority of permutations"),
        Blocks(
            Paragraph(Text("Take a set of m distinct permutations of an n-element set. At every input suppose some image receives more than half of the votes. Two distinct inputs cannot assign a strict majority to the same image because their voter sets would be disjoint.")),
            Describe.Lean(DescribeId.Create("strict-permutation-majority-bound"),
                DeclarationHandle.Create(Owner + "strict_majority_bound"), H("Unique majority and the agreement bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The majority images form a unique permutation. For every natural cutoff t, the necessary bound is n times (floor(m/2) + 1) at most m times t plus the sum over d from 0 to n of choose(n,d) times the number of derangements of d elements times max(0,n−d−t). If the bound fails at any cutoff, some input has no strict-majority image.")),
                    Paragraph(Text("Count agreements with the majority permutation by inputs and by voters. After truncation at t, distinct voters contribute at most the total excess among all permutations. The permutations at distance d from the majority correspond to a choice of d positions and a derangement on those positions. The result includes an empty input set."))),
                DescribeRole.Theorem)),
        []));
}
