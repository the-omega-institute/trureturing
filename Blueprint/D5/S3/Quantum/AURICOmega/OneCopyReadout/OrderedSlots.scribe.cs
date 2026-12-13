using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class OrderedSlotsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026onecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pure-state probes determine stochastic columns",
        H("Pure-state probes determine stochastic columns"),
        Blocks(
            Result("purity-trace-square", "purity_eq_trace_square", "The purity equals the trace of the square", "On Hermitian matrices, reverse slots are complex conjugates. Therefore the dot products in the trace give the same squared-entry weights."),
            Result("diagonal-and-pair-columns", "rows_agree_iff", "Singletons and balanced pairs determine column sums", "Basis states read each diagonal column. Balanced two-label states determine the sum of the two opposite columns. All Hermitian inputs have equal weights on opposite slots."),
            Result("constant-columns", "constant_column_conditions", "Fixed-state output constrains opposite columns", "Each diagonal column equals the output readout. Each pair of opposite columns sums to twice that readout."),
            Result("permutation-columns", "identity_column_conditions", "The permutation case allows a two-column block per edge", "Undo the same monomial permutation on both slot coordinates. Every diagonal column is fixed. Nonnegativity confines each pair of opposite columns to its two slots, and their column sums give the symmetric block."))));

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
