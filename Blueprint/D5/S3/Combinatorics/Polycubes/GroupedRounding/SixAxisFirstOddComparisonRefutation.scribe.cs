using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisFirstOddComparisonRefutationDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SixAxisFirstOddComparisonRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The one-exception physical cutoff on six bilateral axes is at least two.",
        H("A six-axis failure at the first odd comparison"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-axis-first-odd-cutoff-refutation"),
                DeclarationHandle.Create(Module + ".refutes_first_odd_cutoff"),
                H("The six-axis cutoff cannot be at most one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With natural weights (9, 4, 4, 2, 2, 1) and quota 13, the four minimal winning rows can be listed by masks 3, 5, 62 and 25, with axis zero the least significant bit. The column changes are 2, 3, 2, 1, 1 and 2, so the varying exceptional pattern is the column of axis one. Axes three and four share a membership pattern.")),
                    Paragraph(Text("At radius one the real box and the parity grid share their only label vector. At radius five the real axis labels (5, 2, 2, 1, 1, 1) give score two in all four rows. Summing the row scores gives twice the first axis label minus twice the last, so the real optimum is two.")),
                    Paragraph(Text("All parity-grid row scores are even. Reaching score two would force equality in all four rows, with first and last labels five and one. The row equalities then force the labels of axes one and two to be two, which is incompatible with the odd axis grid. The grid labels (5, 1, 1, 1, 1, 1) give minimum score zero.")),
                    Paragraph(Text("The grouped floor gaps at radii one and five are zero and one. The exact finite-window criterion transfers the comparison to the physical cutoff for reachable rectangles and least attainable ticks. Every natural cutoff at most one includes the failed odd starting radius. The least admissible cutoff at six axes remains to be determined."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiveAxisFirstOddComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SmallOddRadiusOnset"))
        ]));
}
