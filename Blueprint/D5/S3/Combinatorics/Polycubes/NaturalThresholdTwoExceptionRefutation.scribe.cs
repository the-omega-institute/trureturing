using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class NaturalThresholdTwoExceptionRefutationDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "NaturalThresholdTwoExceptionRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A natural-threshold minimal-winner family has a two-point even-radius gap.",
        H("A six-pattern natural-threshold counterexample"),
        Blocks(
            Describe.Lean(DescribeId.Create("natural-threshold-two-exception-refutation"),
                DeclarationHandle.Create(Module + ".refutes_natural_threshold_two_exception_floor"),
                H("A natural-threshold cover can attain two points above the grid optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The refuted bound would apply to every even radius and every complete family of minimal winners for natural weights and quota. Enumerate the family in a complete nonempty row order. Choose two distinct occupied membership patterns and require each other pattern to change at most twice between adjacent rows. If the grouped evaluator returns the grid optimum p, the bound asserts that every feasible real threshold s is strictly below p plus two.")),
                    Paragraph(Text("Take six axes with weights (2, 2, 2, 1, 5, 4) and quota 10. The complete minimal winning family has an order with bit masks 23, 29, 30, 27, 56, 49, 50, 39 and 52, with axis zero the least significant bit. The six membership columns are distinct and have 7, 5, 2, 2, 2 and 1 adjacent changes. The two exceptions are the columns of axes zero and one.")),
                    Paragraph(Text("At radius two the doubled normalized counts (1, 1, 1, 1, 2, 2) give score two on each row. The scores of rows 23 and 56 sum to twice the doubled count on axis four, so no common threshold can exceed two. The grid evaluator has optimum zero. Every grid assignment in the six singleton groups has a row of score at most zero, and the zero vector attains zero. The real optimum is exactly the grid optimum plus two."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
