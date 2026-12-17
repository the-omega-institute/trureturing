using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9Mod3QuartetChartDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mod-three quartet chart of the nine-cube",
        H("Solving the signed quartet boundary equations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-mod-three-affine-chart"),
                DeclarationHandle.Create(Module + ".quartet_chart_iff"),
                H("A cycle on pairs fixes the affine origin"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the increasing-axis exterior signs on masks and reduce "
                        + "coefficients modulo three. The pair word P has D P = 0. "
                        + "The quartet word L satisfies D L = -U P and U L = 0 "
                        + "exactly when it is the sum of U(e1 wedge P) and the "
                        + "homogeneous word U D(e1 wedge m) reconstructed from its "
                        + "quartet coefficients containing axis 0 and omitting axis 1.")),
                    Paragraph(Text(
                        "The free coordinates are triples on the other seven axes. "
                        + "The chart solves the mod-three boundary stage of the "
                        + "single-seam reduction for Hong, Wu and Xia Problem 2. "
                        + "Forbidden quartet coordinates become linear equations on "
                        + "the free cubic word. The integer ternary, seam, and "
                        + "support conditions are additional constraints. "
                        + "See Requests #1924, comment 7631448637."))),
                DescribeRole.Theorem)),
        []));
}
