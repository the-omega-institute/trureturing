using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class ExactStochasticLawsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026onecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact stochastic laws on one input copy",
        H("Exact stochastic laws on one input copy"),
        Blocks(
            Result("one-copy-stochastic-laws", "exact_stochastic_laws", "Classify the success action and its stochastic columns", "For a column-stochastic readout, the exact law holds precisely for the scaled monomial action with the stated two-column blocks or the fixed-state action with the stated column sums."),
            Result("fixed-output-realization", "fixed_preparation_exists", "Realize fixed-state preparation by a CP map", "Its Choi matrix is the Kronecker product of the output density with the transposed positive effect."))));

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
