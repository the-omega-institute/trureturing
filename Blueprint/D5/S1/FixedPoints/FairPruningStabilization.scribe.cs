using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.FixedPoints;

internal sealed class FairPruningStabilizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/FixedPoints/FairPruningStabilization";
    private const string Digest =
        "Fair pruning reaches the greatest common fixed subset with sharp call bounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Fair pruning on finite sets"),
        Blocks(
            Paragraph(Text("Quantum Geometry §24.1 treats one repeated deletion rule without "
                + "assuming monotonicity. In the scheduled model, call n applies its indexed rule "
                + "to the state after n calls. Different labels may carry the same rule.")),
            Describe.Lean(
                DescribeId.Create("fair-stabilizes-at-core"),
                DeclarationHandle.Create(Module + ".fair_stabilizes_at_core"),
                H("Fair pruning reaches the greatest common fixed subset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/ConceptDynamics/apt1999essence")),
                Blocks(
                    Paragraph(Text("For a finite ambient set, assume each rule preserves inclusion "
                        + "and only deletes elements, and every label is called arbitrarily late. "
                        + "The union C of all common fixed subsets of the initial set is itself "
                        + "their greatest member. Every state from some finite time onward equals C.")),
                    Paragraph(Text("Monotonicity preserves each common fixed subset under every call "
                        + "and makes their union fixed by every rule. The descending states have a "
                        + "constant tail, and fairness makes that tail common fixed. C is nonempty "
                        + "exactly when the initial set contains a nonempty common fixed subset. "
                        + "Because the empty initial set gives the empty core, all initial sets "
                        + "have the same core exactly when there is no nonempty common fixed set. "
                        + "Apt's Section 2.1, Theorem 7 and Corollary 8, give the qualitative "
                        + "stabilization under reverse inclusion."))),
                DescribeRole.Theorem),
            Result("bounded-stabilizes-by", "bounded_stabilizes_by", "A sharp upper bound on calls",
                "Let d count the initial elements outside C. Assume that each half-open window of "
                + "B calls uses all m indexed labels. A window beginning before arrival at C "
                + "strictly decreases the state. Indeed equal endpoints would make every "
                + "intermediate state constant while all rules act. There are at most d strict "
                + "decreases, so C holds at all times from B times d onward. With one rule, "
                + "each single call is such a window and the bound is d. If d is zero, "
                + "the initial state already equals C."),
            Result("bounded-schedule-exists", "bounded_schedule_exists_iff", "Feasible windows",
                "For m positive, a B-bounded schedule exists exactly when m is at most B. "
                + "The first window must have a distinct call for every label. Conversely, a "
                + "periodic word of length B containing every label meets each label in every "
                + "sliding window. In particular B equal to one allows just one label."),
            Result("sharp-stabilization-witness", "sharp_stabilization_witness", "Schedules attaining the bound",
                "For every positive m at most B and every d, start with the full set of d ordered "
                + "elements. One rule keeps an element exactly when it belongs to the state and "
                + "has a larger companion there. The other labels act by identity. The active rule "
                + "deletes the largest element from each nonempty state. In the multiple-label "
                + "schedule it is called last in each period of length B, yielding effective calls "
                + "at state times B, 2B and so on through B times d. With one label it acts on every "
                + "call. The core is empty and the state equals it exactly from the stated time."),
            Result("fair-delay-unbounded", "fair_delay_unbounded", "Fairness alone allows arbitrary delay",
                "For every label count of at least two and every prescribed time, a fair schedule "
                + "on a one-element ambient set can leave its single eventual deletion pending "
                + "at that time."))));

    private static DocumentBlock Result(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
