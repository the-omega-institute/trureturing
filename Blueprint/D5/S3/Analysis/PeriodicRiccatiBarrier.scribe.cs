using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class PeriodicRiccatiBarrierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strict weighted Riccati gap confines continuous periodic profiles.",
        H("An absolutely continuous periodic Riccati barrier"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-range"),
                DeclarationHandle.Create("D5/S3/Analysis/PeriodicRiccatiBarrier.positive_range"),
                H("Positive profile range under either derivative orientation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let m be locally absolutely continuous with positive period. Suppose the coefficient y is positive and bounded above by Y almost everywhere. Let S be positive and bounded above almost everywhere. The weighted Riccati expression (2y-m)m-2S times the oriented derivative of m is bounded below almost everywhere by a positive gap e. The orientation is either plus or minus one.")),
                    Paragraph(Text("At either extremum of m, a value for which the quadratic bound fails would give a neighborhood where the oriented derivative is bounded above by a strictly negative constant. The absolute continuity fundamental theorem gives a strict decrease on the side that contradicts the extremum. Both extrema are therefore positive and lie in the interval from Y minus the square root of Y squared minus e to Y plus the same square root. In particular e is at most Y squared and the whole profile satisfies the quadratic bound.")),
                    Paragraph(Text("In the planar radiation constraint the two null expansions satisfy these two orientations. The reconstruction supplies y and S and the radiation pressure supplies the strict positive gap. The comparison permits Lipschitz trace profiles with corners. [Planar trace reduction](https://github.com/the-omega-institute/trureturing-experiments/pull/2407) · [Areal-data calculation](https://github.com/the-omega-institute/trureturing-experiments/issues/2803)"))),
                DescribeRole.Theorem)
        ), []));
}
