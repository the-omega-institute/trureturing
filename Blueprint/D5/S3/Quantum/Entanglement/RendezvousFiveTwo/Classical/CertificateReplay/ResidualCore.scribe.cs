using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ResidualCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reduction of each residual win bound to the sound best-response replay.",
        H("Reduction of each residual win bound to the sound best-response replay."),
        Blocks(
            Node("admissiblechoice", "admissibleChoice", "At a selected Bob input the destination must be zero. Otherwise enumerate every legal nonzero destination.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("admissiblechoice-cover", "admissibleChoice_cover", "Any legal Bob table realising the given selection mask chooses one of the admissible destinations at every input.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hintedcheck", "hintedCheck", "Check the captured wins count and replay the residual rows in the chosen party order with the remaining win budget.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hintedcheck-sound", "hintedCheck_sound", "Any two legal deterministic tables realising the selected masks have at most 36 wins if their hinted residual check succeeds.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
