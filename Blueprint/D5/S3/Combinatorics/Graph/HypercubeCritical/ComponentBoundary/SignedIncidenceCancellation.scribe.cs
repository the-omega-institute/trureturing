using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary;

internal sealed class SignedIncidenceCancellationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact cancellation in signed incidence rows",
        H("A loss of two determines one opposite-sign pair"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("loss-two-signed-incidence-normal-form"),
                DeclarationHandle.Create(Module + ".loss_two_signed_incidence_normal_form"),
                H("Delete one opposite-sign pair while preserving every row"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When the number of signed incidences exceeds the total absolute row mass by two, "
                    + "one row contains both signs. Its minority has size one. Removing a positive "
                    + "incidence and a negative incidence from that row preserves every signed count "
                    + "and aligns every remaining incidence with its row sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("loss-two-triangle-quadrilateral"),
                DeclarationHandle.Create(Module + ".loss_two_triangle_quadrilateral"),
                H("The cancelled triangles leave four distinct sides"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When the incidence labels are triangles containing their row edge, the two "
                    + "erased triangles intersect precisely in the cancelled edge. Each triangle "
                    + "adds a different vertex to that edge. The four other edges form the resulting "
                    + "quadrilateral and are pairwise distinct."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("loss-two-oriented-quadrilateral"),
                DeclarationHandle.Create(Module + ".loss_two_oriented_quadrilateral"),
                H("The four sides carry one unit circulation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Conservation at the two endpoints of the cancelled diagonal forces the same "
                    + "signed coefficient along the four cyclic sides. The resulting cycle has "
                    + "unit coefficients, and its orientation is determined by the original "
                    + "coefficient on the diagonal."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "In the rooted (12,18) height configuration for Hong–Wu–Xia Problem 2, "
                + "the triangles supply 3b+6 incidences and their boundary has absolute mass 3b+4. "
                + "The distinguished row is an unoccupied pair face. The two cancelling triangles "
                + "share the corresponding diagonal, reducing the rest of the endpoint search "
                + "to aligned incidences.")),
            Paragraph(Text(
                "https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7601714119"))),
        []));
}
