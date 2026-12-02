using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48LowerPairTraceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48LowerPairTrace.";

    private static DocumentBlock Result(string id, string selector, string title, string statement) =>
        Describe.Lean(DescribeId.Create("c48-lower-pair-" + id), DeclarationHandle.Create(Source + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower-grade pair traces at central charge 48",
        H("Lower-grade pair traces at central charge 48"),
        Blocks(
            Paragraph(Text("Grade zero is the vacuum line and grade two is the conformal line. A symmetric complex bilinear form gives their generators norms 1 and 24. The primary-mode hypotheses give the Virasoro commutator on the vacuum and the signed invariant-form adjoint for each state. Each lower trace is the sum of the two ordered products through grade three.")),
            Result("three", "weightThree_lower_traces", "Two weight-three states",
                "For weight-three primaries a and b, the grade-two trace is −3/4 times the pairing of a and b, and the grade-zero trace is −2 times that pairing. The raising modes act by creation on the vacuum and by three on the conformal generator. The adjoint gives the returning modes."),
            Result("five", "weightFive_lower_traces", "Two weight-five states",
                "Both lower traces vanish for two weight-five primaries because the raising modes kill both lower generators."),
            Result("mixed", "mixed_lower_traces", "A weight-three and a weight-five state",
                "Both lower traces vanish for one weight-three and one weight-five primary. The weight-five raising mode kills each generator and its adjoint kills the return pairing in the other order."))));
}
