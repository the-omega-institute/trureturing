using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class FiniteStateChannelReindexDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relabel a finite quantum channel along a change of computational index.",
        H("Quantum channel for a finite reindexing"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-channel-reindex"),
                DeclarationHandle.Create("D5/S3/Quantum/Foundation/FiniteStateChannelReindex.reindex"),
                H("A finite index equivalence gives a quantum channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use the index equivalence to reindex the rows and columns of an input matrix. " +
                    "The resulting star-algebra map is completely positive. Its trace is fixed " +
                    "because the equivalence permutes the finite sum over the diagonal. The channel " +
                    "is used when the Bell and recovery proofs compare their finite index carriers."))),
                DescribeRole.Definition)),
        []));
}
