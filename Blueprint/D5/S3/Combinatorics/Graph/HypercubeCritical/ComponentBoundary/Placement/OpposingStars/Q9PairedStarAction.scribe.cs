using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars;

internal sealed class Q9PairedStarActionDocument : IScribeDocumentDefinition
{
    private const string Placement =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/";
    private const string Owner = Placement + "OpposingStars/Q9PairedStarAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine action gives an obstruction for paired stars in arbitrary cube coordinates.",
        H("The action on three paired stars"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-paired-star-action"),
                DeclarationHandle.Create(Owner + "no_three_stars_of_cross_distance_six"),
                H("A conditional obstruction for row 2370"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume both shores have occupied degree three, even exterior degree, and no occupied coordinate square. Their separation is at least two. Each of the three labelled pairs provides four occupied core leaves on each shore at an exterior centre. The distance-two displacement masks at one parity are exactly the row 2370 family, and all six centres have the opposite parity. The paired centres differ by the corresponding four-axis mask, and the six off-label cross distances equal six.")),
                    Paragraph(Text("In row 2370 the three cell labels permute their private pairs and the three shared axes together. Swapping within a private pair preserves the contact masks. Exchanging shores adds the corresponding four-axis mask to each centre.")),
                    Paragraph(Text("Translation makes the first centre zero. Two pairs of distance equations restrict the other centres to twenty candidates each. The final pair leaves twenty-eight placements. Kernel-checked witnesses send each placement to one of two representatives, using a common translation to restore the zero centre after relabeling or exchanging shores.")),
                    Paragraph(Text("The same affine map transports both supports. It preserves local degree rules and moves distance-two masks with the induced coordinate permutation and parity shift. The normalized obstruction then applies."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "OpposingStars/Q9ThreePairedStars")),
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9TightDistanceTwoNormalized"))
        ]));
}
