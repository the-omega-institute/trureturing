using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisCutoffFiveRefutationDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SixAxisCutoffFiveRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every uniform physical cutoff for six bilateral axes is at least six.",
        H("A six-axis failure from radius five to radius nine"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-axis-cutoff-five-refutation"),
                DeclarationHandle.Create(Module + ".refutes_cutoff_through_five"),
                H("No six-axis physical cutoff is at most five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The natural weights (7, 3, 3, 3, 1, 1) with quota 9 give the minimal winning rows with masks 3, 5, 14, 9 and 49, in that order, with axis zero the least significant bit. The occupied patterns change 2, 3, 2, 2 and 1 times, respectively, when listed by their first axis. Axis one is exceptional. The last two axes share the fifth pattern.")),
                    Paragraph(Text("The third and fifth rows are complements, so their scores sum to zero for every common label vector. At radius five the real labels (5, 2, 2, 3, 1, 1) make every row score nonnegative. The real optimum is therefore zero.")),
                    Paragraph(Text("On the odd grid each row score is even. A minimum of at least minus one would make all row scores nonnegative. Write the five grouped labels as x0 through x4, with x4 the sum on the final pattern. The complementary rows give x0 + x4 = x1 + x2 + x3. The other three row inequalities give x1, x2 and x3 each at least x4. Those three labels are odd and x4 is even, so x0 is at least 2 x4 + 3, hence at least seven. The radius-five box gives x0 at most five. The grid labels (3, 1, 1, 1, 1, 1) attain minimum score minus two.")),
                    Paragraph(Text("At radius nine the weight vector itself is an odd grid labeling with minimum score zero. The complementary rows again bound both optima by zero. The floor gaps at radii five and nine are one and zero. The finite-window criterion transfers their inequality to the physical period and rules out every natural cutoff at most five."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
