using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ResultDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete certificate yields the exact classical maximum on all ordered promised inputs.",
        H("Complete certificate yields the exact classical maximum on all ordered promised inputs."),
        Blocks(
            Node("fiberbound", "fiberBound", "For every pair of legal destination functions on the sixteen vertices, the number of ordered wins is at most 36.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("deterministic-upper", "deterministic_upper", "Every pair of deterministic full-domain response tables wins at most 72 ordered promised inputs.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("result", "result", "The greatest classical game value is exactly 9/20, attained by a deterministic pair and bounding every shared-random mixture.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
