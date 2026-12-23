using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class RestrictedPermutationQueryOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp two-query composition recovery when the permutations range over finite pools.",
        H("Two Queries of Restricted Permutation Families"),
        Blocks(
            Definition("restricted-permutation-threshold", "threshold", "Pool threshold",
                "For a carrier of size n, the threshold is the product of n and the factorial of n minus two."),
            Definition("restricted-permutation-states", "States", "Admissible pairs",
                "The first table comes from the left pool and the second from the right pool. The two permutations must differ."),
            Definition("restricted-permutation-reach", "Reachable", "Reachable first-table value",
                "A value is reachable if a legal pair has that value at the given position of the first table."),
            Theorem("restricted-permutation-two-entry-fiber-card", "two_entry_fiber_card", "Two prescribed entries",
                "For two distinct input positions and two distinct prescribed outputs, precisely the factorial of n minus two permutations realize both entries.",
                "Transport a chosen realizing permutation to the identity. The resulting permutations fixing the two inputs correspond to the permutations of their complement."),
            Theorem("restricted-permutation-one-entry-fiber-card", "one_entry_fiber_card", "One prescribed entry",
                "Given a different companion input, precisely the factorial of n minus one permutations realize a prescribed entry.",
                "Partition the single-entry fiber by the image of the companion input and sum the two-entry fiber counts."),
            Theorem("restricted-permutation-dependent-card", "dependent_card", "A determined entry bounds the pool",
                "If the value at one input determines the value at a different input throughout a finite pool, the pool size is at most the threshold.",
                "Partition the pool by the first value. In a nonempty part the other value is fixed and different. Composing with the inverse of one representative reduces that fiber to permutations fixing two inputs, equivalent to permutations of their complement. Sum the fiber bounds over the possible first values."),
            Theorem("restricted-permutation-collision", "collision", "A same-answer pair with different second values",
                "Above the threshold, for every ordered pair of different input positions there are two permutations in the pool that agree at the first and differ at the second.",
                "Absence of such a pair would make the second value constant on each fiber of the first."),
            Theorem("restricted-permutation-reachable-iff", "reachable_iff", "Reachable values are attained values",
                "If every left-table permutation has an admissible distinct right partner, a first answer is reachable exactly when some left table attains it.",
                "Use the legal pair for the forward implication. Conversely choose an admissible right partner for the given left table."),
            Theorem("restricted-permutation-order", "exact_order_of_large_pools", "Forced order above the pool threshold",
                "Suppose the finite carrier has at least three elements. The left pool must have size strictly greater than the threshold, and "
                + "the right pool strictly greater than the threshold plus one, or the threshold if the pools are disjoint. Exact recovery of the composition from two returned values "
                + "holds precisely when the first query reads the first table at the target input and the second query reads the second table "
                + "at the first answer throughout the reachable answers.",
                "The right pool after removing the fixed left table still has a same-answer pair for any two different inputs. "
                + "The left pool after removing a fixed right table has more members than a single-entry fiber, so its target value varies. "
                + "These facts exclude reading one table twice. For an incorrect first-table position, choose a collision from the full left pool "
                + "and a right table distinct from both witnesses. For a right-first query choose an admissible intermediate value distinct from "
                + "its queried position and use the right-pool collision. The same right-pool argument excludes an incorrect second key on any "
                + "reachable branch. With the specified keys the second answer equals the target."),
            Theorem("restricted-permutation-sharp", "sharply_recoverable", "Sharpness for a common pool",
                "For every carrier of size at least three and every two distinct inputs x and j, there is a common pool of size "
                + "the threshold plus one. A protocol recovers the composition for all ordered pairs of different permutations from the pool, "
                + "even though it reads the second table at j when the reachable first answer is x.",
                "Choose a fixed-point-free function omitting x. Take all permutations whose value at x is that function applied to "
                + "their value at j, then add the identity. Each possible value at j contributes one full two-entry fiber. If the first "
                + "answer is x, the first permutation is the identity and the second belongs to the constrained family. The function "
                + "then recovers the desired entry from the answer at j. On the other branches the protocol follows the composition."),
            Theorem("restricted-permutation-disjoint-sharp", "sharply_recoverable_disjoint", "Sharpness for two disjoint pools",
                "For every carrier of size at least three and every two distinct inputs x and j, there are disjoint pools both of size "
                + "exactly the threshold. A protocol is exact throughout the admissible pairs and reads the right table at j "
                + "when the reachable first answer is x.",
                "Use the same right-table constraint. On the left take a constraint family for a second fixed-point-free function which "
                + "differs pointwise from the right-table function and sends j to x. Both pools consist of full two-entry fibers and are "
                + "disjoint. The left pool contains the identity, so the exceptional branch is reachable, and the same decoding rule works."))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
