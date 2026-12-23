using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpiderExactness;

internal sealed class SpiderExactConnectedObstructionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Finite attachment certificates rule out the connected counterexamples at orders six and eight.",
            "evidence-not-specified-by-formal-manifest"),
        H("Connected exact spider hosts at orders six and eight"),
        Blocks(
            Describe.Lean(DescribeId.Create("connected-obstructions-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("Candidate counterexamples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The claim asserts that there is a connected exact host on eight vertices or a connected " +
                    "exact host on six vertices without a set of four vertices whose induced graph can be " +
                    "labeled as a spanning subgraph of the four-vertex path."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("connected-obstructions-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Exclusion of both counterexamples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The checked vertex attachments give an empty representative cover at order eight. " +
                    "At order six, each representative has a checked set of four vertices whose induced graph " +
                    "fits within the four-vertex path, and an isomorphism transports the witness to any " +
                    "connected exact host of that order."))),
                DescribeRole.Theorem)),
        []));
}
