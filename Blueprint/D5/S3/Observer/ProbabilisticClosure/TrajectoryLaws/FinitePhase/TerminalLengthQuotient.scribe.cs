using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase;

internal sealed class TerminalLengthQuotientDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite remaining-read observations lose exactly the terminal obligations, not the active response law.",
        H("Terminal Length Quotient"),
        Blocks(
            Paragraph(Text("The source is theorem 31.2 of Recursive Relational Observation: Future Response Sufficiency, continuing the finite two-phase window. A signed carrier consists of two n-coordinate activity vectors and three terminal coordinates. The coordinates distinguish pending bit zero, pending bit one, and delivered. Signed masses are algebraic coordinates, not claims of physical preparation. The finite rate interval and distinctness are exactly those of the previous owner.")),
            Node("collapsed-window-fibers", "collapsedWindow_eq_iff", "The finite collapsed carrier",
                "For distinct rates in the stated interval, equality of the paired activity window and the sum of three terminal coordinates is exactly equality of the two activity mass vectors and equality of the terminal sums. The existing fixed linear inverse supplies the active implication."),
            Node("terminal-kernel", "kernel_exact", "Two terminal difference directions",
                "The unmarked window of a signed carrier vanishes if and only if the activity block is zero and the terminal triple has form (a,b,-a-b). The two free terminal coordinates express the original pending-zero minus delivered and pending-one minus delivered directions."),
            Node("collapsed-onto", "collapsedWindow_surjective", "The signed quotient is onto",
                "Every paired window with an arbitrary real zero-length coordinate has a signed preimage: use the existing active inverse and place the terminal sum at delivered. This is not a statement that arbitrary signed vectors can be prepared by native histories."),
            Node("signed-rank", "signed_window_rank", "Exact signed rank",
                "The range of the collapsed linear window is the entire product of the active window and one real terminal coordinate; its real dimension is 2*n+1."),
            Node("terminal-transcript-injective", "terminal_transcript_injective", "The three original terminal transcripts are different",
                "Pending zero and pending one have their respective label at initial index zero and their unique legal Stop at index one; delivered has no further event. Equality of initial visible controls alone forces equality of the terminal labels."),
            Node("native-terminal-transcript", "terminal_native_transcript", "Original native terminal transcript",
                "For every stream, the native drive at a pending cut performs exactly the legal Stop and no paid read. At a delivered cut the positive-index drive is absent. The visible transcript is exactly the deterministic terminal transcript with that label."),
            Node("terminal-count", "terminal_transcript_count", "The original remaining-read count forgets the obligation",
                "The first delivered index is one in a pending cut and zero in a delivered cut; in both cases the number of Read operations in that prefix is zero."),
            Node("terminal-law", "terminal_transcript_law", "Conditional terminal response law",
                "At an initialized legal terminal history, positive finite normalization of the original joint event gives the Dirac measure at its deterministic terminal transcript, independently of the depth posterior."),
            Node("zero-length-terminal", "terminal_length_law", "Every terminal projects to length zero",
                "Push the original transcript law forward by the existing transcriptCount. All three terminal laws become the same Dirac measure at some zero."),
            Node("active-zero-absent", "active_length_zero_absent", "Active rows cannot collide with terminal rows",
                "The original active read-length law gives zero probability to length zero; each legal stopped word in either active phase is nonempty."),
            Node("actual-fiber-classification", "actual_terminal_fibers", "Complete actual unmarked fibers",
                "For two legal fourth-segment cuts, equality of unmarked length laws is equivalent to equality of the original transcript laws or both cuts being terminal. The active-active case consumes the prior complete original recovery theorem. This qualitative fiber result does not require finite support."),
            Node("reachable-terminal-histories", "terminal_histories_reachable", "All terminal responses are actually reachable",
                "From one legal third-latched active p cut, append the original zero-return completion word with the specified bit; for delivered append its original legal Stop. All three cuts are attainable in the same installed native interface."),
            Node("terminal-tag-equivalence", "terminal_laws_eq_iff_tag", "Terminal labels are exactly the retained response",
                "Equality of two original terminal response laws is equivalent to equality of their terminal labels, by equality of the three distinct Dirac transcripts. No old output bit is recovered at delivered."),
            Node("stop-permission-obstruction", "zero_length_does_not_determine_stop0", "Original Stop0 permission does not descend",
                "The reachable pending-zero and pending-one cuts have the same zero-read length law. Native Stop0 is legal at the former and absent at the latter. The absence is not a new zero-cost rejection or read operation."),
            Node("finite-length-equivalence", "actual_finite_window_iff_length_law", "Finite unmarked window suffices",
                "For two legal fourth-segment cuts with installed priors supported on one common finite depth embedding, equality of the first n odd, first n even, and zero remaining-read probabilities is equivalent to equality of the full unmarked law. The active case uses the previously proved finite recovery; terminal cases and cross-category exclusion use the exact zero-length probabilities."),
            Node("actual-length-lower-bound", "actual_length_decoder_lower_bound", "Actual unmarked fixed linear dimension",
                "For one installed positive prior on n known depths, use the 2*n linearly independent actual survival rows and one reachable terminal row. The latter is independent since it alone has unit zero-length coordinate. If any arbitrary history features admit one fixed linear decoder of these actual length probabilities, their dimension k is at least 2*n+1. The finite window itself attains this dimension."),
            Node("finite-marked-equivalence", "actual_marked_window_iff_transcript", "Restore the original terminal mark",
                "The first n odd and n even length probabilities together with the probabilities of each of the three initial visible terminal controls recover the full original transcript law for the common finite support. On active rows all mark probabilities are zero; on a terminal row they form its unit basis vector. This is a readout of the original response, not an installation of another operation."),
            Node("actual-marked-lower-bound", "actual_marked_decoder_lower_bound", "Actual marked fixed linear dimension",
                "The same 2*n actual survival rows have a disjoint active block, and all three reachable terminal rows carry distinct unit mark basis vectors. These 2*n+3 rows are independent. Every arbitrary encoding decoded by one fixed linear map into these actual response probabilities needs k at least 2*n+3. The marked window attains it. No nonlinear decoder bound or unknown-support finite decoder is asserted. Affine dimension and an infinite-dimensional rank statement are not part of this finite delivery."))));

    private static DocumentBlock.Describe Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
