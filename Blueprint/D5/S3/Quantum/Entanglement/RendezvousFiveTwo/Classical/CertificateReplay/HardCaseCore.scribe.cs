using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCaseCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Split law with the initial rows and proposed choices for residual case (63,960).",
        H("Split law with the initial rows and proposed choices for residual case (63,960)."),
        Blocks(
            Node("initialrows", "initialRows", "Literal rows of the residual best-response problem for masks 63 and 960.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("choices", "choices", "Literal legal Bob destination choices for mask 960.", DescribeRole.Definition, AssessedProvenance.FromRepo()),


            Node("split-sound", "split_sound", "When every allowed root branch passes, the replay at that root split passes.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
