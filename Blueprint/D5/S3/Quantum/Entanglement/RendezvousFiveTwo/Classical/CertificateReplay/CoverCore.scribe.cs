using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class CoverCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sound pruned enumeration of dense selection masks by additive bit weights.",
        H("Sound pruned enumeration of dense selection masks by additive bit weights."),
        Blocks(
            Node("score", "score", "Read the additive score of a bit pattern against the ordered pairs of bit weights.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("maxscore", "maxScore", "Sum the coordinatewise maximum of the two possible weights.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("candidates", "candidates", "Enumerate candidate bit patterns, pruning a prefix only when its maximum possible score is below the target.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("candidates-complete", "candidates_complete", "Every in-range bit pattern meeting the target occurs in the pruned candidate enumeration.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("weights", "weights", "For each Bob selection bit, the selected contribution is 32 times its degree into Alice’s selection and the unselected contribution is 37.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("threshold", "threshold", "The dense-meeting inequality corresponds to the threshold 37 times the sum of Alice’s selection size and ten.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("dense-candidates", "dense_candidates", "Every Bob mask satisfying the dense condition is in the pruned enumeration for the Alice mask.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
