using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conjugacy carries the edges to the normal action. Full support excludes the isolated-vertex alternatives, leaving a graph isomorphism to a listed witness.",
        H("Transport back to the support"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusreduction-support-iso-of-certified"),
                DeclarationHandle.Create(Prefix + "support_iso_of_certified"),
                H("Transport back to the support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Conjugacy carries the edges to the normal action. Full support excludes the isolated-vertex alternatives, leaving a graph isomorphism to a listed witness."))), DescribeRole.Theorem)),
        []));
}
