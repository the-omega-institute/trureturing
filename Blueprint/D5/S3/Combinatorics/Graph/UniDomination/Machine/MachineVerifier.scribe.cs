using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination.Machine;

internal sealed class MachineVerifierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "NP verification of the weak graph threshold.",
        H("NP verification of the weak graph threshold"),
        Blocks(Describe.Lean(
            DescribeId.Create("threshold-language-in-np"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier.thresholdLanguage_inNP"),
            H("thresholdLanguage_inNP"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The verifier rejects malformed adjacency words and uses one bit per vertex to select a packing. It checks disjoint closed neighborhoods and compares the squared weight to the cleared squared threshold."))),
            DescribeRole.Theorem))));
}
