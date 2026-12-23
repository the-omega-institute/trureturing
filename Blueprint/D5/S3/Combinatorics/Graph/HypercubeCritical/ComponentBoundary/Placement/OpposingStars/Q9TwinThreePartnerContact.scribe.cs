using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars;

internal sealed class Q9TwinThreePartnerContactDocument : IScribeDocumentDefinition
{
    private const string Placement =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two midpoint rows of a twin three-partner contact select a common direction.",
        H("Midpoint directions at a twin three-partner contact"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-twin-contact-common-direction"),
                DeclarationHandle.Create(Placement +
                    "OpposingStars/Q9TwinThreePartnerContact.exterior_midpoints_choose_same_high_axis"),
                H("Both midpoints choose the same high axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume two separated induced cubic supports in the nine-cube are balanced for the Huang signing. Take a realized distance-two contact at a fixed parity on axes a and b. At that parity the partners of a lie among b, p, and q, and the partners of b lie among a, p, and q.")),
                    Paragraph(Text("Each midpoint row on the opposite shore contains the known contact direction and one of p and q. Different choices force two opposite exterior corners of a coordinate square to have precisely the other two corners as neighbors. The negative Huang square forbids these two cancellations, so the choices agree."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9DegreeThreeContactOrbit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9CoherentExteriorFragment"))
        ]));
}
