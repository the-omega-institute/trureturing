using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKProofAcceptanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKProofAcceptance";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Replay two physical observations on one annotated SK input and verify its declared type.",
        H("Proof acceptance from two executions on one annotated input"),
        Blocks(
            Paragraph(Text("The evidence provides a fuel bound for each program and a claimed "
                + "normal form. Replay starts both machines on the same context and original "
                + "annotated term. A fixed loader either places the bits under the head or puts "
                + "them in the first stack register with literal boundaries. "
                + "Compare the entire result frame and the entire claimed normal "
                + "form frame. Distinguish exhaustion, faults and negative halts.")),
            Result("replay-iff", "replay_iff", "What a successful replay reads",
                "Acceptance requires both complete comparisons at the given budgets. The first "
                + "program returns the accepted type code and the second returns the claimed "
                + "normal term encoded with the original context. Together these reads suffice."),
            Result("replay-conclusions-unique", "replay_conclusions_unique", "The accepted claim is unique",
                "At fixed input, increasing either budget preserves its successful output bits. "
                + "Decoding those complete type and term frames shows that any two accepted "
                + "claims agree on the asserted type and on the normal form."),
            Result("accept-sound", "accept_sound", "Acceptance preserves the declared type",
                "Under the actual checking and evaluation contracts, a positive replay gives "
                + "the declared type to the input and the selected normal form. Preservation "
                + "along the extracted source path gives the final typing judgment."),
            Result("accepted-iff-type", "accepted_iff_type", "Completeness for a given term",
                "For a typed term, source normalization supplies a finite path. The two "
                + "execution contracts then supply finite target budgets and the same normal "
                + "form frame. Actual verifier acceptance conversely gives the typing judgment."),
            Result("derives-iff-acceptance", "derives_iff_acceptance", "Existence of an accepted derivation",
                "Under both execution contracts, quantify over annotated terms and apply the Hilbert equivalence. "
                + "The verifier replays a supplied term and supplied evidence."))));
}
