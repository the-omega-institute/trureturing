using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Dynamics;

internal sealed class ScheduledQueueDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/Dynamics/ScheduledQueue.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a nontrivial finite additive alphabet, with at most one queue length of steps in the window, the number of initial queues that make all rows vanish throughout the window for every initial row vector is zero or an exact power of the alphabet size.",
        H("Universal Zero Windows in an Additive Queue"),
        Blocks(
            Describe.Lean(DescribeId.Create("additive-queue-update"),
                DeclarationHandle.Create(Owner + "step"), H("Scheduled update"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The selected row receives the head word. The remaining queue words shift forward and the tail receives the head plus or minus the old row. The updated row and tail recover the old row, and the inverse shift recovers the rest of the queue. The update is an additive equivalence."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("additive-queue-evolution"),
                DeclarationHandle.Create(Owner + "evolve"), H("Evolution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The address at time t determines the update from time t to time t+1. Composing the updates gives an additive equivalence from the initial state to the state at any finite time."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-window-observation"),
                DeclarationHandle.Create(Owner + "observation"), H("Rows and queue prefix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The observation at time t consists of the full row vector and the first h words of the queue. It is surjective because the state evolution is invertible and any queue prefix can be extended by zeros."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("universal-zero-queue"),
                DeclarationHandle.Create(Owner + "Good"), H("Universal zero queue"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed schedule, a good initial queue makes every row vector vanish at times t through t+h inclusive, for every choice of initial rows."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-window-observation-criterion"),
                DeclarationHandle.Create(Owner + "zero_window_iff"), H("Inclusive zero window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When h does not exceed the queue length, the h head words read from time t onward are precisely the first h queue words at time t. If all rows vanish throughout the window, each of those words must be zero when written. Conversely, if those words and the initial rows of the window are zero, each update preserves the zero row vector. When h is zero only the row vector at time t is tested."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-queue-first-pass"),
                DeclarationHandle.Create(Owner + "exists_good_before_return_iff"), H("First-pass criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If t+h is at most the queue length, a good initial queue exists exactly when every row has already been selected before time t. With the zero initial queue, every such write places zero in the selected row. If a row has not been selected, a nonzero initial value on that row is still present at time t. This uses a nontrivial additive group."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-queue-count"),
                DeclarationHandle.Create(Owner + "card_good"), H("Exact finite count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A good initial queue exists exactly when the zero initial queue is good. The observation separates additively into an initial-row term and an initial-queue term. Universal success forces the row term to vanish, and the good queues are then the kernel of the remaining surjective homomorphism.")),
                    Paragraph(Text("Over a nontrivial finite group with q elements, if the zero queue is good, the first t addresses cover the row type, which is therefore finite. The queue length L is at least the number of rows plus h. The number of good queues is q to the power L minus the number of rows minus h. Otherwise the count is zero. These conclusions apply at arbitrary t with h at most L. The visit coverage test specifically uses the first-pass assumption of the preceding theorem."))),
                DescribeRole.Theorem))));
}
