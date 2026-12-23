using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class NormalizedSliceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized lower and upper gaps vary monotonically along order slices.",
        H("Monotonicity of the normalized lower gap"),
        Blocks(Describe.Lean(
            DescribeId.Create("lowergapratio-monotoneon"),
            DeclarationHandle.Create(Module + ".lowerGapRatio_monotoneOn"),
            H("Monotonicity of the normalized lower gap"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("On positive-mass slices with a marked value strictly between zero and one, the "
                        + "conditional mean gap to the predecessor maximum, divided by the marked value, is "
                        + "nondecreasing. Rescale by the marked value and apply the real slice truncation "
                        + "inequality. Order duality and coordinate reflection give the opposite monotonicity for "
                        + "the upper gap divided by one minus the marked value."))),
            DescribeRole.Theorem))));
}
