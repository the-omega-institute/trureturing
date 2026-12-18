using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical;

internal sealed class RendezvousClassicalCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dense-meeting and coordinate symmetry reduction for arbitrary legal deterministic tables in one parity class.",
        H("Dense-meeting and coordinate symmetry reduction for arbitrary legal deterministic tables in one parity class."),
        Blocks(
            Node("fiberbound-of-certificate", "fiberBound_of_certificate", "Complete orbit coverage and the dense normal mask certificate imply at most 36 wins for every pair of legal destination tables in one parity class.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
