using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class ResidualSpectralTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform quotient fibres compress the partial transpose.", H("Uniform quotient fibres compress the partial transpose"),
        Blocks(Describe.Lean(DescribeId.Create("compressed-partial-transpose"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/ResidualSpectralTransport.compressed_partial_transpose"),
            H("Uniform quotient fibres compress the partial transpose"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Given the residual character subspace and positive record mass, the original conditional matrix and the compressed character matrix have exactly the same partial-transpose trace norm up to the cardinality of the evaluation kernel. This multiplier is derived by pushing the character sum through the surjective evaluation map."))),
            DescribeRole.Theorem))));
}
