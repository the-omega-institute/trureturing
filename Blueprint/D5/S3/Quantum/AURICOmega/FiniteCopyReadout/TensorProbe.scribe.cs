using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyTensorProbeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/TensorProbe.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One polynomial for each Kraus matrix entry",
        H("One polynomial for each Kraus matrix entry"),
        Blocks(
            Result("flat-tensor-amplitudes", "packet_is_tensor", "A tensor amplitude counts the non-base indices", "A reference index contributes one, and each other index contributes the common phase. The exponent counts the non-base indices."),
            Result("kraus-output-factor", "kraus_on_pure_probe", "The evaluated Kraus polynomial gives the unnormalized output", "Summing the outer products of the Kraus images gives the product of the evaluated polynomial matrix and its adjoint."))));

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
