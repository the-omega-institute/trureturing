using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OneExceptionResidueLossDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Polycubes + "GroupedRounding/OneExceptionResidueLoss";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One exceptional membership pattern costs at most three score points under rounding, with a one-point bound when the offsets agree modulo four.",
        H("Score loss with one exceptional membership pattern"),
        Blocks(
            Describe.Lean(DescribeId.Create("one-exception-residue-loss"),
                DeclarationHandle.Create(Module + ".single_exception_residue_loss"),
                H("Grid scores with one exceptional membership pattern"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At any natural radius, fix a complete nonempty row order and designate one occupied membership pattern. Every other occupied pattern changes at most twice. For each real score threshold s feasible in the original count box, there is an attainable integer threshold p with p at least s minus three. The same p is at least s minus one when all original row offsets agree modulo four.")),
                    Paragraph(Text("Reflect the counts for patterns absent from the root row. The columns recording disagreement with the root are intervals outside the designated pattern. Subtract the common oriented root offset from every row. The remaining offset differences are even, so each splits into a multiple of four and a remainder in {0, 2}. Dropping the remainders costs at most two points, or zero when the original offsets agree modulo four. The one-column slice rounding bound costs at most one further point. Add back the common oriented root offset to cancel its initial subtraction. Restoring each nonnegative remainder can only raise the corresponding row score. The minimum of the restored integer row scores gives p."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "GroupedEvenExceptionalColumn")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalGroupedScore"))
        ]));
}
