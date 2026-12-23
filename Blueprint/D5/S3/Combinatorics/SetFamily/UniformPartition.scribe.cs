using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class UniformPartitionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/UniformPartition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a nonempty finite ground set, equal two- and three-part partitions in the same hereditary family force equal partitions at every divisor count k >= 2.",
        H("Uniform Partitions in Hereditary Families"),
        Blocks(
            Describe.Lean(DescribeId.Create("has-uniform-partition"),
                DeclarationHandle.Create(Prefix + "HasUniformPartition"), H("Uniform partitions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite ground set, a predicate on its subsets, and natural numbers "
                    + "k and t, a uniform partition has exactly k nonempty, pairwise disjoint parts that cover "
                    + "the ground set. Every part has cardinality t and satisfies the predicate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("all-uniform-partitions-of-two-three"),
                DeclarationHandle.Create(Prefix + "all_uniform_partitions_of_two_three"),
                H("Two and three equal partitions of a nonempty finite set in one hereditary family force divisor counts k >= 2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let X be a nonempty finite set of cardinality n and let H be a family "
                        + "closed under taking subsets. Suppose X partitions into two members of H "
                        + "of size n/2 and into three members of H of size n/3. For every divisor k of n "
                        + "with k at least two, X partitions into k members of H of size n/k.")),
                    Paragraph(Text("If k is even, split each of the two original halves into k/2 pieces. "
                        + "The three-part hypothesis gives the case k=3. For odd k at least five, "
                        + "the prescribed size is even, say 2d. If a row of the three-part partition "
                        + "contains at least d elements from each half, take d from each half in that row. "
                        + "The two residual halves then have sizes divisible by 2d.")),
                    Paragraph(Text("Otherwise each row is deficient on at least one side, and two rows "
                        + "are deficient on the same side. Those two rows together contain at least d "
                        + "elements from that half since the third row has size n/3. Take all x elements "
                        + "from the first deficient intersection and d-x from the second. Each row has "
                        + "enough elements on the other side to fill its piece to 2d. The two pieces "
                        + "consume d and 3d elements from the respective halves. The residual sizes "
                        + "are multiples of 2d, so split them inside their original halves."))),
                DescribeRole.Theorem))));
}
