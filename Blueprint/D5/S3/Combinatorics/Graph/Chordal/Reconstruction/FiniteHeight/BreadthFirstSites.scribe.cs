using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight;

internal sealed class BreadthFirstSitesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a connected finite chordal graph, assume the predecessor weights agree within each nonroot cohort and satisfy the specified cohort-mass identity. If the path counters are bounded by B, the reconstruction cap is 4 − 1/(1+2B).",
        H("Breadth-first site estimates"),
        Blocks(Describe.Lean(DescribeId.Create("main"),
            DeclarationHandle.Create(Module + ".exists_connected_cohort_potential"),
            H("The connected weighted potential"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Each breadth-first site uses the shadow anchor, one predecessor, and the edge to the current vertex. Two triangle curls bound the site diameter. Comparing a shared predecessor gives the horizontal estimate, and matching all sites gives the one-cohort estimate."))), DescribeRole.Theorem))));
}
