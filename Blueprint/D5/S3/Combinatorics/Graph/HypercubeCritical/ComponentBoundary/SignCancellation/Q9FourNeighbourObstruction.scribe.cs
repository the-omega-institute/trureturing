using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation;

internal sealed class Q9FourNeighbourObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four aligned neighbours in the signed nine-cube",
        H("Cancellation across opposite square corners"),
        Blocks(
            Paragraph(Text("Hong, Wu and Xia ask whether the nine-cube contains 258 points inducing maximum degree three. In the seven-active-axis contact problem, four endpoint labels can align at an exterior row. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
            Describe.Lean(
                DescribeId.Create("q9-opposite-corner-alignment"),
                DeclarationHandle.Create(Prefix + "terms_eq_of_twoTermExterior"),
                H("A two-term exterior row aligns the other corner"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If an exterior corner sees only the two intermediate vertices of a coordinate square, its row makes their signed contributions cancel. The Huang square has sign product minus one, so the same vertices contribute equally at the opposite corner."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-four-aligned-neighbours"),
                DeclarationHandle.Create(Prefix + "four_terms_aligned"),
                H("Three opposite-corner rows align four contributions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply opposite-corner alignment along a path of three pairs of flip directions. A nonzero label at the initial neighbour makes the common term nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-neighbours-required"),
                DeclarationHandle.Create(Prefix + "eight_le_occupied_of_four_aligned"),
                H("Four equal unit terms require eight occupied neighbours"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The other terms must cancel a sum of absolute value four. Since each occupied neighbour contributes at most one in absolute value, at least four more neighbours are occupied."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-no-seven-neighbour-pattern"),
                DeclarationHandle.Create(Prefix + "no_seven_neighbour_pattern"),
                H("A subcubic support excludes the pattern with seven neighbours"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The four occupied neighbours place the centre outside the support by the degree bound. Apply the exterior row equation and the eight-neighbour bound.")),
                    Paragraph(Text("For the canonical 6-by-8 contact torus, saturation of two opposite endpoints leaves at most seven available neighbours in this row. The coordinate normalization and saturation argument are recorded in the research proof. https://github.com/the-omega-institute/trureturing-requests/issues/1108#issuecomment-7393738803"))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang"))
        ]));
}
