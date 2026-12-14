using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyProbeTensorCompatibilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tensor probes and the physical purity",
        H("The tensor probes and the physical purity"),
        Blocks(
            Result("normalized-probe-copies", "probe_eq_identical_copies", "The normalized test input is a tensor product of one density", "Taking a product of trace-one copies gives exactly the normalization of the tensor outer product."),
            Paragraph(Text("For a Hermitian output, the total squared block weight equals the trace of the output square. Apply the Frobenius trace identity on the product index and use Hermitian symmetry.")))));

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
