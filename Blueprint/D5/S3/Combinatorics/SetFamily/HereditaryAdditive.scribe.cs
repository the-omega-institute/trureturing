using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class HereditaryAdditiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/HereditaryAdditive.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hall matching closes feasible hereditary partition counts under nonnegative sums.",
        H("Additive Closure for Hereditary Equal Partitions"),
        Blocks(
            Describe.Lean(DescribeId.Create("uniform-partition"),
                DeclarationHandle.Create(Prefix + "UniformPartition"), H("Uniform partitions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An equivalence from a finite ground set to a rectangle with k rows "
                    + "and n/k columns presents a partition into k equal parts. Each row must lie in the "
                    + "specified family of subsets."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("uniform-partition-of-sum"),
                DeclarationHandle.Create(Prefix + "uniformPartition_of_sum"),
                H("Additive closure at divisor counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a finite nonempty ground set have n elements and let its admissible "
                        + "sets be closed under taking subsets. Suppose that each count a(i) in a finite "
                        + "indexed family admits a uniform partition. Choose arbitrary natural coefficients "
                        + "u(i). If their weighted sum k divides n, there is a uniform partition into k "
                        + "admissible parts of size n/k.")),
                    Paragraph(Text("Give each block of source partition i exactly u(i) copies with n/k "
                        + "slots per copy. An element may use a slot when it belongs to its source block. "
                        + "For any subset of elements, the number of blocks it meets in each partition, "
                        + "times that partition's block size, bounds its cardinality. Weighting these "
                        + "inequalities gives Hall's bound. The matching is bijective because there are "
                        + "n slots. Each new block lies in its source block and is therefore admissible."))),
                DescribeRole.Theorem))));
}
