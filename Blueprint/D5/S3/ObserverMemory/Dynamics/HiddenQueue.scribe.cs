using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Dynamics;

internal sealed class HiddenQueueDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/Dynamics/HiddenQueue.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a complete traversal that visits each row once before the queue returns, the two parity sums characterize target compatibility with the full final state. Each compatible target determines its initial queue.",
        H("Target Fibers of a Hidden Additive Queue"),
        Blocks(
            Describe.Lean(DescribeId.Create("hidden-queue-state"),
                DeclarationHandle.Create(Owner + "State"), H("State"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The state records the current rows, the two frame values, and the ordered queue."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-step"),
                DeclarationHandle.Create(Owner + "step"), H("Update at one address"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the target from the rows to express the update as the existing scheduled queue equivalence. The selected row becomes the target plus the incoming word. The outgoing word is the incoming word plus the target-minus-old-row error. Swap the frames and add the error to the second frame. An empty queue leaves the state unchanged and is never read during the complete traversals in the theorems."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-schedule"),
                DeclarationHandle.Create(Owner + "run"), H("Scheduled execution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The address list is fixed and its updates are executed in order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-frame-recurrence"),
                DeclarationHandle.Create(Owner + "frameRun"), H("Frame recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each ordered error swaps the two current frame values and then adds to the second."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-parity-sums"),
                DeclarationHandle.Create(Owner + "paritySums"), H("Even and odd sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Number the first visited row zero. The first sum is taken over the even positions, and the second over the odd positions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-final-state"),
                DeclarationHandle.Create(Owner + "finalState"), H("Final state of one traversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The traversal is given by a bijection from the ordered positions to rows. The initial queue consists of one incoming word for each row in visit order, followed by an arbitrary suffix. Thus no appended word returns during the traversal."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-target-compatibility"),
                DeclarationHandle.Create(Owner + "compatible_iff"), H("Exact compatibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At each visit the old row is still its initial value. The appended word is the final value of that row minus its initial value. The final queue therefore begins with the original suffix and ends with those differences in visit order.")),
                    Paragraph(Text("To match a given final state, the candidate incoming word is the observed final row minus the candidate target row. The suffix is fixed. The remaining condition is equality of the even and odd sums of target values. The equal initial frames and rows cancel from the frame comparison, including an odd number of visits."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hidden-queue-fitting-targets"),
                DeclarationHandle.Create(Owner + "Fits"), H("Fitting target tables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A target fits when some initial queue prefix and suffix give the same complete final state from the fixed initial rows and frames."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hidden-queue-target-count"),
                DeclarationHandle.Create(Owner + "card_fits"), H("Target fiber cardinality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For at least two rows, the first position of each parity is fixed by the parity sum and the remaining values, which are free. With zero or one row only one target fits.")),
                    Paragraph(Text("For a finite alphabet, the count is the alphabet size raised to the number of rows minus two, with the subtraction truncated at zero. The Lean statement uses Nat.card and also covers an infinite alphabet under its convention."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hidden-queue-single-row-range"),
                DeclarationHandle.Create(Owner + "fits_value_iff"), H("Single-row range"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the parity class of the queried position contains another position, every requested value is possible. The change can be offset at the other position in that parity class. A singleton parity class fixes the queried value."))),
                DescribeRole.Theorem))));
}
