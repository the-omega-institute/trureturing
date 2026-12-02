using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedWeightTwelveTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary mixed weight-twelve zero-mode trace",
        H("The ordinary mixed weight-twelve zero-mode trace"),
        Blocks(Describe.Lean(
            DescribeId.Create("c48-mixed-weight-twelve-trace-zero-of-lower"),
            DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedWeightTwelveTrace.mixed_trace_zero_of_lower"),
            H("Vanishing from lower-grade products and Ward traces"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let a and x be homogeneous states of weights three and k, with k a natural number at most eight. Assume finite-dimensional natural grades, zero grade one, vanishing grade-three traces of every iterate block for a and x, and vanishing of both ordered mode products through grade three on each natural grade below three. Then the weight-twelve zero-mode trace of a acting on x with mode k−10 is zero."))),
            DescribeRole.Theorem))));
}
