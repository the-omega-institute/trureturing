using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class UniformPermutationQuerySuccessDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite carrier I has size n ≥ 3. The tables A and B are independent uniform permutations, and x is the target input. Count correct composition predictions from two deterministic entry queries.",
        H("Uniform Two-Query Permutation Composition"),
        Blocks(
            Definition("uniform-permutation-branch-maximum", "branchMaximum", "Optimal branch count",
                "For a carrier of size n, write m for the factorial of n minus one, l for the factorial of n minus two, and P for the factorial of n. " +
                "After a prescribed first answer, the branch maximum is m squared for querying one table twice, mP for A(x) followed by B at the first answer, " +
                "2m squared for reading B then A at the target input, and Pl for the remaining mixed orders."),
            Definition("uniform-permutation-success-count", "successCount", "Success count",
                "Count the ordered permutation pairs on which the chosen decoder of the two answers returns the composition at the target input. The two permutations are independent, and equal permutations are included."),
            Theorem("uniform-permutation-exact-count", "exact_success_count", "Exact optimal count for a fixed adaptive policy",
                "For any carrier of size at least three and every first key and second-key function of the first answer, every deterministic decoder succeeds on at most the sum of the branch maxima. There is a decoder attaining this sum.",
                "Partition the successful pairs by the first answer. The one- and two-entry permutation fiber counts determine each branch by distinguishing the two table choices and the queried positions. Independently choose an attaining decoder for each first-answer branch."),
            Definition("uniform-permutation-success-fraction", "successFraction", "Uniform success fraction",
                "Divide the success count by the number of ordered pairs of permutations, the square of the factorial of n."),
            Theorem("uniform-permutation-first-target-fraction", "first_target_fraction", "First query at the target input of A",
                "For a fixed second-query policy, let c be the number of first answers for which the policy queries B at that answer, u the number for which it queries B at another position, and v the number for which it queries A. The best success fraction is (c + u/(n-1) + v/n)/n.",
                "Sum the three types of branch maxima and divide by the number of ordered pairs. The factorial recurrence gives the three fractions, and the exact count supplies attainment."),
            Theorem("uniform-permutation-first-other-fraction", "first_other_fraction", "First query at a different input of A",
                "With the first query at an input other than the target input, every adaptive policy and decoder has success fraction at most 1/(n-1). This fraction is attained while querying B at an input different from the first answer on every branch.",
                "The mixed-order branch maximum is at least the same-table branch maximum. Sum that bound over all first answers and use an attaining mixed-order policy."),
            Theorem("uniform-permutation-first-second-fraction", "first_second_table_fraction", "First query in B",
                "With the first query anywhere in B, every adaptive policy and decoder has success fraction at most 2/n. Reading A at the target input on the second query attains the bound.",
                "Reading A at the target input splits each branch into the case where its answer is the queried B input and all other values. Both parts contribute the same count. The remaining query types have no greater branch maximum."))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
