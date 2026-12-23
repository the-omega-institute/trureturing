using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars;

internal sealed class Q9ThreePairedStarsDocument : IScribeDocumentDefinition
{
    private const string Placement =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/";
    private const string Owner = Placement + "OpposingStars/Q9ThreePairedStars.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two normalized placements of three opposing Huang stars have no cubic completion.",
        H("Three paired stars obstruct a cubic shore"),
        Blocks(
            Paragraph(Text("In Hong, Wu and Xia's nine-cube problem, mask row 2370 has three four-coordinate cliques. The local star argument assigns an opposing pair of centres to each clique. Coordinate permutations and exchange of the shores reduce the relative placements to two representatives. https://github.com/the-omega-institute/trureturing-requests/issues/1108#issuecomment-7400399772")),
            Describe.Lean(
                DescribeId.Create("q9-three-paired-star-obstruction"),
                DeclarationHandle.Create(Owner + "no_three_paired_stars"),
                H("Neither normalized placement has a cubic shore"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix one representative and the twelve core leaves on the opposite shore. Separation and the prescribed distance-two masks rule out some vertices on the first shore. Cubicity at occupied vertices and even neighbour counts at exterior vertices give its remaining clauses.")),
                    Paragraph(Text("Each clause follows from the normalized cube hypotheses. The two LRAT derivations are checked in Lean. The theorem takes the normalized placement as a hypothesis."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9TightDistanceTwoCNF")),
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9SharedContactGeometryReplay"))
        ]));
}
