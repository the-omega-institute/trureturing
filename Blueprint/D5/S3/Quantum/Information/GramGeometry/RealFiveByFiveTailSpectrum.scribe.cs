using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveTailSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilinear product zeros force covariance energy past the sixth and seventh eigenvalues.",
        H("Covariance energy beyond the leading modes"),
        Blocks(Describe.Lean(
            DescribeId.Create("sixth-and-seventh-prefix-bounds"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds"),
            H("Bounds for six and seven leading eigenvalues"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the outputs of a finite real five-by-five norm composition have dimension " +
                    "at least seven. Its raw output covariance has trace 25. The sum of its six " +
                    "largest eigenvalues is at most 22, and the sum of its seven largest eigenvalues " +
                    "is at most 23.")),
                Paragraph(Text(
                    "Project the composition to the leading output eigenspaces. The real bilinear " +
                    "zero theorems in dimensions (3, 5, 6) and (4, 5, 7) yield three and two " +
                    "unit product inputs, respectively, that are killed by these projections. " +
                    "Their first factors can be chosen orthonormally by successive restriction to " +
                    "orthogonal complements. Bessel's inequality puts one unit of trace in the " +
                    "covariance tail for each of these product inputs."))),
            DescribeRole.Theorem))));
}
