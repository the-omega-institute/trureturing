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
            Result("checker-replay", "checker_replay", "The checker reads the exact annotated type",
                "A successful read of the complete type code gives the typing judgment. Every typed "
                + "input produces that read at some finite physical budget."),
            Result("accept-sound", "accept_sound", "A positive replay preserves typing",
                "The accepted original term and its selected irreducible output both have the declared type."),
            Result("accepted-iff-type", "accepted_iff_type", "Completeness for the submitted annotated term",
                "Typing supplies finite budgets for both actual executions and a valid normal form. "
                + "An accepted submission supplies the converse typing judgment."),
            Result("derives-iff-acceptance", "derives_iff_acceptance", "Derivability and existence of a submission",
                "The final statement quantifies over both a term and its evidence. The executable "
                + "entry consumes those supplied values."))));
}
