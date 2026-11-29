using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class MarkedRecorderCoordinatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical coordinates realize the computed residual phase law.", H("Physical coordinates realize the computed residual phase law"),
        Blocks(Describe.Lean(DescribeId.Create("actual-walsh-fibre"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderCoordinates.actualWalsh_fibre"),
            H("Physical coordinates realize the computed residual phase law"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The actual Born operator becomes a conditional Walsh matrix after the local shifts and coordinate changes. A nondegenerate retained pairing and vanishing cross action on the shift image supply the phases, and finite group fibres supply the averaging; an independent Bell mixture is not a premise."))),
            DescribeRole.Theorem))));
}
