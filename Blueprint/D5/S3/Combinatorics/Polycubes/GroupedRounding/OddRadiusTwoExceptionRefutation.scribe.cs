using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddRadiusTwoExceptionRefutationDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedRounding/OddRadiusTwoExceptionRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A six-axis natural-threshold cover with two exceptional patterns refutes the odd-radius floor formula for a wall-free rectangle.",
        H("An odd-radius two-exception floor counterexample"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-radius-two-exception-floor-refutation"),
                DeclarationHandle.Create(Module + ".refutes_two_exception_odd_floor"),
                H("The real-score floor can exceed the earliest attainable tick"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The proposed extension uses a complete nonempty order of the minimal winners of a natural threshold whose winning sets are the feasible positive sets of the rectangle. At odd radius, with distance at least the number of bilateral axes, it would give the earliest tick by substituting the real grouped optimum into the floor formula. It allows two distinct occupied membership patterns without the usual two-change restriction.")),
                    Paragraph(Text("Take all six left margins equal to one, right margins (2, 2, 3, 3, 4, 4), and coarse distance fourteen. The margin-gap weights are (1, 1, 2, 2, 3, 3), the base capacity is twenty-four, and the quota is eight. The complete minimal winning sets, in order, have masks 29, 30, 45, 46, 52, 51 and 56, with axis zero the least significant bit. Their column change counts are (5, 6, 1, 2, 2, 1).")),
                    Paragraph(Text("At radius three the labels (1, 1, 2, 2, 3, 3) give a common score of four. The average of the scores at masks 52 and 56 is minus both first labels plus both last labels, which is at most four on the interval from one to three. The grid restricts every label to one or three. Its best score is two by exhaustive kernel-checked enumeration, attained at (3, 1, 3, 3, 3, 3).")),
                    Paragraph(Text("The exact timing inequality and the verified complete cover give least attainable tick forty-eight. Substituting the real optimum instead gives forty-nine. This refutes the claim for the actual rectangle at width four."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FillTimePeriodicity"))
        ]));
}
