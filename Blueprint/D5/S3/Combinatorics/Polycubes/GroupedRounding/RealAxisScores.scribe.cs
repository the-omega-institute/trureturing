using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class RealAxisScoresDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "RealAxisScores";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common vector of real axis labels realizes exactly the feasible grouped thresholds.",
        H("Real axis labels and grouped scores"),
        Blocks(
            Describe.Lean(DescribeId.Create("real-grouped-score-iff-axis-labels"),
                DeclarationHandle.Create(Module + ".real_score_iff_axis_labels"),
                H("The same feasible thresholds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take any finite cover on a finite set of axes and a nonempty listing that contains each row, allowing repetitions. At any natural radius a real threshold is feasible in the grouped count box exactly when one vector of real axis labels meets that threshold on every cover row. Each axis label lies between the radius modulo two and the radius.")),
                    Paragraph(Text("For the reverse implication, sum the axis labels over each occupied membership pattern. The sum lies between the two endpoint labels times the number of axes in that pattern. Subtract the lower endpoint sum and divide by two to obtain the grouped count. The identity between the two endpoints and the grouped capacity gives the count bounds. Every listed row has a common sign on axes of the same pattern, so the grouped counts preserve its score.")),
                    Paragraph(Text("For the forward implication, give each axis the average label of its occupied pattern and use the complete listing to recover the threshold on every cover row. The correspondence also holds with no axes or at radius zero. It concerns the real scores used in the discrepancy, leaving the parity-grid comparison and uniform cutoff questions separate."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "MembershipParityFill"))
        ]));
}
