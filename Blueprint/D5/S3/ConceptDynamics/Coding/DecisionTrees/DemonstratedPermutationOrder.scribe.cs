using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class DemonstratedPermutationOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact query budgets for evaluating the composition order selected by a demonstration.",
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
                "Read both tables at the prescribed finite set of keys. The readout is indexed by these keys. A fixed list of addresses returns a tuple obtained from this readout by ordering its entries and repeating entries when required."),
            Theorem("demonstrated-order-adaptive-upper", "adaptive_upper", "Four reads for arbitrary public parameters",
                "For any d, e, and x in a type with decidable equality, there is a correct deterministic adaptive protocol taking exactly four reads on every admissible input.",
                "Read A(d) and then B(A(d)). Compare the second answer with e, and choose the corresponding composition order for two reads at x. The last returned entry is the selected target."),
            Theorem("demonstrated-order-adaptive-budget", "adaptive_budget_iff", "Exact adaptive budget",
                "If n is at least six, a deterministic adaptive protocol and decoder correct on all legal inputs exist with at most budget reads on every legal input if and only if d = x or budget is at least four. The demonstration answer e is arbitrary.",
                "Two reads compute P(d). Its comparison with e selects the order for two reads at x. When d = x the legal input type is empty. For d different from x, choose a base pair of permutations constructed from transpositions on six distinct labels, using different patterns according to whether e coincides with either input. Four legal modifications change the target, each changing answers on a separate block of keys. If the execution on the base pair avoids a block, the corresponding modification yields the same full transcript by induction along that execution. This contradicts recovery, so at least four reads occur on the base pair."),
            Theorem("demonstrated-order-fixed-criterion", "fixed_recoverable_iff", "Exact criterion for fixed addresses",
                "If n is at least eight, the target on the legal pairs can be recovered from a fixed set of keys if and only if d = x or at most one entry of each table is unread. The public answer e may be arbitrary.",
                "When d = x, the promise would require P(d) to differ from itself, so every decoder is correct on the empty legal input type. A permutation is determined by all but one entry. For d different from x, for any two unread entries of one table, extend partial injections to two permutations. In the selected order the other table routes d to a third address and x to the first unread address. The first table sends the third address to e. Choose the unselected endpoints to avoid e and both candidate query answers. Swapping the two unread entries then preserves the promise and every read while changing the target. Exchanging the two table names gives the same obstruction for the other table."),
            Theorem("demonstrated-order-fixed-budget", "fixed_budget_iff", "Exact fixed-address budget",
                "If n is at least eight, there is a fixed set of at most budget addresses and a decoder correct on all legal inputs if and only if d = x or budget is at least 2(n-1).",
                "For d = x the empty key set suffices. Otherwise the complement of any correct set injects into the two table labels by the fixed-address criterion, so at most two addresses may be omitted. The same criterion permits omitting any single address in each table, attaining the bound."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
