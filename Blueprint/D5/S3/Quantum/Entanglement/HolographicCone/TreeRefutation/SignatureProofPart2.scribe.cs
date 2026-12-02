using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation;

internal sealed class SignatureProofPart2Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Remaining branches of the signature certificate",
        H("Remaining branches of the signature certificate"),
        Blocks(
            Paragraph(Text(
                "The remaining subtree starts with the membership test for coalition mask 124."
                + " Its leaves identify a signature-table entry or a clause contradicted by the assignment.")))));
}
