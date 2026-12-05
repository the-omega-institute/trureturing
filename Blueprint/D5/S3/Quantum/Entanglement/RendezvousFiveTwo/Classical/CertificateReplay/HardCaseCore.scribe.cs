using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCaseCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked rows, legal root destinations and split law for residual case (63,960).",
        H("Checked rows, legal root destinations and split law for residual case (63,960)."),
        Blocks(
            Node("initialrows", "initialRows", "Literal rows of the residual best-response problem for masks 63 and 960.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("choices", "choices", "Literal legal Bob destination choices for mask 960.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("initialrows-eq", "initialRows_eq", "The literal initial rows equal the rows obtained from the original residual construction at masks 63 and 960.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("choices-eq", "choices_eq", "The literal choices equal the admissible choices from mask 960.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("count-eq", "count_eq", "Exactly 12 wins are captured at the selected meeting vertex for masks 63 and 960.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("split-sound", "split_sound", "When every allowed root branch passes, the replay at that root split passes.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("root-choices", "root_choices", "The allowed destinations at Bob input 3 are 1, 2, 5, 6, 7, 9, 10, 11 and 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
