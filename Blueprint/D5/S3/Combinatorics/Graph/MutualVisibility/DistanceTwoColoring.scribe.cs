using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class DistanceTwoColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/babu2025distance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite colorings by distance-two mutual-visibility classes.",
        H("Distance-two mutual-visibility coloring"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("distance-two-color-fiber"),
                DeclarationHandle.Create(Prefix + "colorFiber"),
                H("Color class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The fiber of a color contains the vertices mapped to it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distance-two-color-fiber-membership"),
                DeclarationHandle.Create(Prefix + "mem_colorFiber"),
                H("Membership in a color class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A vertex lies in the fiber exactly when it has the given color."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("distance-two-is-coloring"),
                DeclarationHandle.Create(Prefix + "IsColoring"),
                H("Distance-two visibility in every color class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Each pair of distinct equally colored vertices has a geodesic of length at most two in the original graph whose internal vertices have a different color."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distance-two-pair-check"),
                DeclarationHandle.Create(Prefix + "PairCheck"),
                H("Pairwise adjacency criterion"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Distinct equally colored vertices are adjacent or have a common neighbor of a different color."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distance-two-pair-check-equivalence"),
                DeclarationHandle.Create(Prefix + "pairCheck_iff_isColoring"),
                H("The pairwise criterion is equivalent to distance-two visibility coloring"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "An edge gives a geodesic of length one. For nonadjacent vertices a two-edge walk is a geodesic. A geodesic of length two uses a middle vertex outside the color class."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("distance-two-colorable"),
                DeclarationHandle.Create(Prefix + "Colorable"),
                H("Feasible palette size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A palette of size n is feasible if there is a distance-two mutual-visibility coloring into it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distance-two-coloring-number"),
                DeclarationHandle.Create(Prefix + "chi"),
                H("Minimum palette size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The distance-two mutual-visibility coloring number is the least feasible palette size."))),
                DescribeRole.Definition)),
        []));
}
