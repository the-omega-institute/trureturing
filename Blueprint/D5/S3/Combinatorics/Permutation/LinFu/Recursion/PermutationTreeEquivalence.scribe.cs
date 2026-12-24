using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Recursion;

internal sealed class LinFuRecursionPermutationTreeEquivalenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Induction on order gives a threshold-preserving permutation-to-tree equivalence.",
        H("Induction on the order"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-recursion-permutation-tree-equivalence"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence.thresholdTreeMatch"),
                H("Induction on the order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For h ≤ n, use the shared cut and recurse on the smaller factors. Combine their equivalences on each fiber, including the unary root case and the empty fibers when the bounds are incompatible. The zero-order fiber is a singleton on each side. Specializing to h = 0 gives the unrestricted permutation-to-tree equivalence."))),
                DescribeRole.Definition)),
        []));
}
