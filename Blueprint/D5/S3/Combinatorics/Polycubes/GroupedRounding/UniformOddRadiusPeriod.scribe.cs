using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class UniformOddRadiusPeriodDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "UniformOddRadiusPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of bilateral axes determines a common period and an explicit starting radius.",
        H("Uniform odd-radius periodicity"),
        Blocks(
            Describe.Lean(DescribeId.Create("uniform-odd-radius-onset"),
                DeclarationHandle.Create(Module + ".explicit_common_odd_onset"),
                H("A common period with an explicit onset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each dimension d from zero up to the axis count k, bound the absolute "
                        + "determinant of a binary matrix by floor(sqrt((d + 1)^(d + 1)) / 2^d). "
                        + "Let N be the largest of these bounds and Q the least "
                        + "common multiple of the positive integers up to N. Set C = 8(k + 1)Q² "
                        + "and B = (2(2 + 2k + 2^k)C + 1)^(k + 2^k). For every complete cover listing, "
                        + "the floor gap at radius 2(n + Q) + 1 equals the gap at radius 2n + 1 "
                        + "whenever n is at least QB.")),
                    Paragraph(Text("Choose an optimal vertex using the finite score polytope. "
                        + "The kernel of its tight row normals is zero. Fix the axes at integer box endpoints. "
                        + "Subtract a reference tight row from the other tight rows and divide by two. "
                        + "The fixed axes contribute right-hand sides of the same parity, and column sign "
                        + "changes turn the remaining system into a binary one. The bordered matrix and "
                        + "Hadamard's inequality give the denominator bound. The grid optimum and the "
                        + "floored real optimum then share an affine increment in each residue class. "
                        + "The fixed-cover score shift supplies the common increment, and bounded integer "
                        + "threshold witnesses give an explicit point from which both optima attain it."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-physical-odd-radius-onset"),
                DeclarationHandle.Create(Module + ".explicit_common_physical_onset"),
                H("The same period applies to the least attainable tick"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a reachable wall-free rectangle with distance at least its bilateral "
                        + "axis count and a complete listing of an exact cover. The optimal fill-rate theorem "
                        + "gives a least attainable tick at each width, which is one greater than its radius. "
                        + "The physical gap equals the grouped floor gap at that tick."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-period-sorted-threshold-window"),
                DeclarationHandle.Create(Module + ".physical_common_period_iff_sorted_threshold_window"),
                H("A finite test for a proposed common period"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A shift of 2p has a single onset valid for every reachable exact-cover "
                        + "instance in the stated distance range exactly when the comparisons hold on "
                        + "QB ≤ n < QB + Q for the nonempty minimal natural-threshold covers with "
                        + "nonincreasing weights. "
                        + "One bijective listing per cover suffices. The natural-threshold realization theorem "
                        + "supplies a reachable rectangle with sufficient distance for each tested cover. "
                        + "In the other direction, deleting redundant rows and renumbering the axes preserve "
                        + "the real and grid scores used in the gap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-axis-physical-common-period"),
                DeclarationHandle.Create(Module + ".six_axis_physical_period"),
                H("A common radius period on six bilateral axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For six bilateral axes the determinant bound gives N = 14 and Q = 360360. "
                        + "The radius shift is 720720. The least positive common period and the least onset "
                        + "remain open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "ArbitraryCoverOddPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "FillTimePeriodicity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "ConvexFillRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionCutoffLowerBound")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "MinimalCoverCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SortedCoverCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SmallOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/AbsoluteValues/Heights/Hadamard"))
        ]));
}
