using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation;

internal sealed class SignatureProofPart1Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Initial branches of the signature certificate",
        H("Initial branches of the signature certificate"),
        Blocks(
            Paragraph(Text(
                "The initial unit steps and branches enumerate candidate cut signatures or rule out assignments by checked clauses."
                + " The remaining subtree is supplied by the second part of the certificate.")))));
}
