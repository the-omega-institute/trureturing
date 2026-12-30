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
                        + "and B = (2(2 + 2k + 2^k)C + 1)^(k + 2^k). Fix any finite family of subsets of the "
                        + "k axes and any surjective listing indexed by m + 1 rows. The floor gap is the floor "
                        + "of half the real optimum minus half the grid optimum. Its values at radii "
                        + "2(n + Q) + 1 and 2n + 1 are equal for every natural n at least QB.")),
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
                H("The gap at the least attainable tick has the same period"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a reachable wall-free rectangle of distance D with an indexing of "
                        + "its bilateral axes by Fin k, k ≤ D, and a surjective listing of an exact cover. "
                        + "For each n ≥ QB, the least attainable ticks exist at widths 2n + 2 and "
                        + "2(n + Q) + 2. The physical gap at radius 2n + 1 evaluated at the first tick "
                        + "equals the physical gap at radius 2(n + Q) + 1 evaluated at the second tick. "
                        + "The physical gap at each width is the floored relaxed time minus its least tick. "
                        + "The optimal fill-rate theorem supplies the ticks and the exact timing identity "
                        + "reduces both gaps to the grouped floor gap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-period-sorted-threshold-window"),
                DeclarationHandle.Create(Module + ".physical_common_period_iff_sorted_threshold_window"),
                H("A finite test for a proposed common period"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For all natural k and p, the following two conditions are equivalent. "
                        + "First, there is a natural K such that for every reachable rectangle with k indexed "
                        + "bilateral axes, distance at least k, an exact cover and surjective listing, the "
                        + "physical gaps at least ticks for radii 2n + 1 and 2(n + p) + 1 agree for every n ≥ K. "
                        + "Second, take any nonempty inclusion antichain M of axis subsets and any "
                        + "nonincreasing natural weights and natural quota such that an axis subset "
                        + "contains a row of M exactly when its total weight reaches the quota. There is "
                        + "a bijective listing of M for which the grouped floor gaps at 2n + 1 and "
                        + "2(n + p) + 1 agree for every natural n with QB ≤ n < QB + Q.")),
                    Paragraph(Text("The natural-threshold realization theorem supplies a reachable rectangle "
                        + "with sufficient distance for each tested cover. In the other direction, deleting "
                        + "redundant rows and renumbering the axes preserve the real and grid scores used "
                        + "in the gap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-axis-physical-common-period"),
                DeclarationHandle.Create(Module + ".six_axis_physical_period"),
                H("A common radius period on six bilateral axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For six bilateral axes the determinant bound gives N = 14 and Q = 360360. "
                        + "With reachability, distance at least six and a surjective exact-cover listing, "
                        + "the gaps evaluated at the respective least ticks at radii 2n + 1 and "
                        + "2n + 1 + 720720 agree for n ≥ QB, using Q and B at six axes. "
                        + "The least positive common period and the least onset remain open."))),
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
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/AbsoluteValues/Heights/Hadamard"))
        ]));
}
