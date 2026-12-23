using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class DemonstratedPermutationOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact query budgets for recovering an order of composition from a demonstration.",
        H("Permutation Query Budgets Under a Demonstrated Order"),
        Blocks(
            Paragraph(Text("Let A and B be unknown permutations of a finite type I of size n. Put P = B after A and Q = A after B. "
                + "A public demonstration gives input d and answer e, and a public query gives input x. Each read selects one of the two tables and returns the value at one address.")),
            Entry("demonstrated-order-legal", "Admissible", "Admissible pairs",
                "The four endpoints P(d), P(x), Q(d), and Q(x) are pairwise distinct, and e is either P(d) or Q(d)."),
            Entry("demonstrated-order-target", "selected", "Selected query endpoint",
                "Return P(x) if e = P(d), and return Q(x) otherwise. On an admissible pair this uses the unique order that realizes the demonstration."),
            Entry("demonstrated-order-world", "World", "Legal input type",
                "The subtype of permutation pairs satisfying the promise at the given public demonstration and query."),
            Entry("demonstrated-order-protocol", "Protocol", "Deterministic adaptive protocol",
                "A passive protocol on the existing permutation query keys. At each node its choice of the next subtree depends on the returned table entry."),
            Entry("demonstrated-order-observe", "observe", "Adaptive transcript",
                "Execute the protocol on a legal pair and record the keys and their returned values in order."),
            Entry("demonstrated-order-fixed-read", "fixedRead", "Fixed-address readout",
                "Read both tables at the prescribed finite set of keys. The readout is indexed by these keys."),
            Theorem("demonstrated-order-adaptive-budget", "adaptive_budget_iff", "Exact adaptive budget",
                "If n is at least six and d, e, x are pairwise distinct, a deterministic adaptive protocol and a decoder correct on all legal inputs exist with at most budget reads on every legal input if and only if budget is at least four.",
                "Two reads compute P(d). Its comparison with e selects the order for two reads at x. For the lower bound, choose three distinct labels outside d, e, x and construct a base pair from transpositions. Four legal modifications change the target, each changing answers on a separate block of keys. If the execution on the base pair avoids a block, the corresponding modification yields the same full transcript by induction along that execution. This contradicts recovery, so at least four reads occur on the base pair."),
            Theorem("demonstrated-order-fixed-criterion", "fixed_recoverable_iff", "Exact criterion for fixed addresses",
                "If n is at least eight and d differs from x, the target on the legal pairs can be recovered from a fixed set of keys if and only if at most one entry of each table is unread. The public answer e may be arbitrary.",
                "A permutation is determined by all but one entry. Conversely, for any two unread entries of one table, extend partial injections to two permutations. In the selected order the other table routes d to a third address and x to the first unread address. The first table sends the third address to e. Choose the unselected endpoints to avoid e and both candidate query answers. Swapping the two unread entries then preserves the promise and every read while changing the target. Exchanging the two table names gives the same obstruction for the other table."),
            Theorem("demonstrated-order-fixed-budget", "fixed_budget_iff", "Exact fixed-address budget",
                "If n is at least eight and d differs from x, there is a fixed set of at most budget addresses and a decoder correct on all legal inputs if and only if budget is at least 2(n-1).",
                "The complement of any correct set injects into the two table labels by the fixed-address criterion, so at most two addresses may be omitted. The same criterion permits omitting any single address in each table, attaining the bound."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
