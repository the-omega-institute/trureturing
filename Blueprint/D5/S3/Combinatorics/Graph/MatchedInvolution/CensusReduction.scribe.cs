using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a support a of type SupportGraphs b 6 and vertex order n, assume Certified targets n k for each k with twice k at most n. Conjugacy carries the edge set to the normal action, and three orbit extensions give a terminal representative. Full support transfers to the representative, so TerminalCovers gives a target isomorphism. The Boolean terminal rows establish coverage by verifying a specified isolated vertex or a specified isomorphism.",
        H("Transport back to the support"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusreduction-support-iso-of-certified"),
                DeclarationHandle.Create(Prefix + "support_iso_of_certified"),
                H("Transport back to the support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a support a of type SupportGraphs b 6 and vertex order n, assume Certified targets n k for each k with twice k at most n. Conjugacy carries the edge set to the normal action, and three orbit extensions give a terminal representative. Full support transfers to the representative, so TerminalCovers gives a target isomorphism. The Boolean terminal rows establish coverage by verifying a specified isolated vertex or a specified isomorphism."))), DescribeRole.Theorem)),
        []));
}
