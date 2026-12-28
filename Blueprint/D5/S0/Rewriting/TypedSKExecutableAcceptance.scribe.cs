using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKExecutableAcceptanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKExecutableAcceptance";

    private static DocumentBlock Result(string id, string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed word-network checker and normalizer verify the same annotated SK proof.",
        H("Proof acceptance using the two fixed word networks"),
        Blocks(
            Paragraph(Text("The checker reads the canonical bits under the tape head. The normalizer "
                + "receives those same bits in the first register of its tape. Both replay budgets "
                + "belong to the supplied evidence.")),
            Result("read-halt", "read_halt", "Read a complete terminal tape",
                "If a target halts at the supplied budget on its loaded input with an encoded tape, "
                + "reading the same target at that budget returns the decision and the tape output. "
                + "Both halves of the submitted proof use this readback."),
            Result("checker-replay", "checker_replay", "The checker reads the exact annotated type",
                "A successful read of the complete type code gives the typing judgment. Every typed "
                + "input produces that read at some finite physical budget."),
            Result("accept-sound", "accept_sound", "The two terminal tapes certify the reduction",
                "When the submission is accepted, both networks halt at the supplied "
                + "budgets on the original input. The first tape carries the declared type result. "
                + "The second decodes to the original context and the claimed normal term. "
                + "Both terms have the declared type. The source strategy reaches the claimed "
                + "term in finitely many steps and cannot reduce it further."),
            Result("accepted-iff-type", "accepted_iff_type", "Completeness for the submitted annotated term",
                "Use the checker halt and the normalizer threshold to construct evidence for a typed input. "
                + "An accepted submission supplies the converse typing judgment."),
            Result("derives-iff-acceptance", "derives_iff_acceptance", "Derivability and existence of a submission",
                "The final statement quantifies over both a term and its evidence. The executable "
                + "entry consumes those supplied values."))));
}
