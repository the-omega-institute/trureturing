using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class RootCoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete coverage of dense normal ordered mask pairs.",
        H("Complete coverage of dense normal ordered mask pairs."),
        Blocks(
            Node("caselist", "caseList", "The explicit list of dense normal Bob masks for each representative Alice mask.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("reject", "reject", "Check the proposed decrease of the ordered pair key, or the membership of the pair in the case list.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("reject-sound", "reject_sound", "For a normal pair, a successful rejection check forces its Bob mask to belong to the case list.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("checkcandidates", "checkCandidates", "Replay all proposed normality steps for a candidate list.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("checkcandidates-sound", "checkCandidates_sound", "For a normal pair represented among the checked candidates, the Bob mask occurs in the case list.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("root-covered", "root_covered", "Every dense normal pair whose Alice mask is a representative has its Bob mask in the case list.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
