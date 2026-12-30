using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Dynamics;

internal sealed class SwapQueueReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A swap queue admits a trace bijection and an exact criterion for recovering visited truth from retained final coordinates.",
        H("Retained readouts of an old-error queue"),
        Blocks(
            Describe.Lean(DescribeId.Create("swap-queue-trace"),
                DeclarationHandle.Create(Owner + "run_trace"),
                H("Chronological emissions and the untouched suffix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite address list and an initial queue with at least one word for every visit. At each visit the old error is truth minus the stored gate. The update writes truth plus the incoming head, emits the old error and advances the two frames by the given frame recurrence. In the binary group these sums and differences are XOR.")),
                    Paragraph(Text("The final queue is the untouched suffix followed by the emitted words in chronological order. With initial gates fixed, the visited truth and consumed input prefix are in bijection with the emissions and the final visited gates. Each first emission gives truth minus the initial gate. Each later emission is the negative of the incoming word at the preceding visit to that row. Its final gate is truth plus the incoming word at the last visit. These relations allow the input prefix to be reconstructed along each address chain."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("swap-queue-recovery"),
                DeclarationHandle.Create(Owner + "recovery_iff"),
                H("Exact recovery with retained coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix initial gates and frames and take a nontrivial additive commutative word group. Allow arbitrary truth and initial queue at the fixed length. A chosen visited truth restriction admits a decoder exactly when, for each chosen row, its first emission is retained or its corresponding final frame and every other emission in that frame are retained.")),
                    Paragraph(Text("Number emissions from zero. The frame collecting an emission is the first or second final component according to whether the emission index plus the visit count is even or odd. Retained final gates and untouched suffix coordinates cannot improve the criterion. When a first emission is missing, changing it preserves any retained coordinates if its frame is missing. If the frame is kept and another member is missing, opposite changes at the two missing positions preserve the frame sum. The trace bijection makes these changes realizable with the same final gates and suffix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("swap-queue-unknown-gates"),
                DeclarationHandle.Create(Owner + "unknown_gates"),
                H("Complete observation with unknown initial gates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When initial gates are unrestricted, any replacement truth can give the same complete final state. Keep the initial frames and untouched queue suffix, then reconstruct initial gates and a consumed input prefix from the same emissions and final gates using the replacement truth. For a nontrivial group this gives ambiguity at every visited row."))),
                DescribeRole.Theorem)),
        []));
}
