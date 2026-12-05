using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class OrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete descent coverage of all ten-bit selection masks.",
        H("Complete descent coverage of all ten-bit selection masks."),
        Blocks(
            Node("checkstep", "checkStep", "Check the proposed representative-membership or strictly decreasing transposition step.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("stepsound", "stepSound", "A successful step either establishes membership in the representatives or supplies a strictly decreasing transposition.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("chunk", "chunk", "Check a finite block of the ten-bit masks against its proposed descent steps.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("orbit-cover", "orbit_cover", "Every ten-bit mask is a representative or has a strictly decreasing transposition.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
