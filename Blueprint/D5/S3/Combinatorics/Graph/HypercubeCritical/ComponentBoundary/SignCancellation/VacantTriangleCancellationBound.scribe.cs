using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation;

internal sealed class VacantTriangleCancellationBoundDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A global cancellation bound for triangles avoiding occupied edges",
        H("A potential order charges uncovered triangles to opposing incidences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vacant-triangle-cancellation-budget"),
                DeclarationHandle.Create(Module + ".card_uncovered_le_cancellation_budget"),
                H("The number of uncovered triangles is at most the cancellation budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Order vertices by nondecreasing potential and keep the cyclic orientation of each "
                    + "triangle. On a vacant edge the signed incidence is the potential at the first "
                    + "endpoint minus the potential at the second. Hence the forward count is the "
                    + "minority. A triangle has a forward edge because three distinct vertices cannot "
                    + "decrease around a cycle. The forward incidence sets on vacant edges cover all "
                    + "triangles that avoid occupied edges. Their total cardinality bounds the cover."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For the rooted (12,18) height configuration of the order-102 Huang problem, "
                + "the four singleton coefficients define the potential on vacant pair faces. "
                + "The boundary loses two incidences, so at most one selected triangle can avoid "
                + "all selected pair faces.")),
            Paragraph(Text(
                "https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7602503147"))),
        []));
}
