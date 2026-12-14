using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyFiniteUpperDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One flag per shift achieves the bound for any positive copy count",
        H("One flag per shift achieves the bound for any positive copy count"),
        Blocks(
            Result("finite-copy-first-marginal", "discard_tail_of_copies", "Discarding the remaining copies returns the first copy", "The canonical discard channel takes the partial trace over the tail. The tail tensor of unit-trace factors has trace one."),
            Result("finite-copy-attainment", "exact_flagged_mixture_on_copies", "Any positive number of copies admits the labelled realization", "Compose the canonical discard channel with the one-copy channel for the flagged mixture."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
