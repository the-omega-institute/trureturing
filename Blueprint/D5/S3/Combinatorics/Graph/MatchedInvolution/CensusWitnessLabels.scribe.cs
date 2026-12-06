using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusWitnessLabelsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusWitnessLabels.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each labeled terminal target is isomorphic to its corresponding support witness.",
        H("The labeled terminal targets"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censuswitnesslabels-targetiso"),
                DeclarationHandle.Create(Prefix + "targetIso"),
                H("The labeled terminal targets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each labeled terminal target is isomorphic to its corresponding support witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censuswitnesslabels-targets"),
                DeclarationHandle.Create(Prefix + "targets"),
                H("Targets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Use the twenty-two label lists as the terminal target map."))), DescribeRole.Definition)),
        []));
}
