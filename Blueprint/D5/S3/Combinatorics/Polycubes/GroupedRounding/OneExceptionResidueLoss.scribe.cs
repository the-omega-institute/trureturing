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
                    Paragraph(Text("Fix a complete nonempty row order and designate one occupied membership pattern. Every other occupied pattern changes at most twice. For every real score threshold feasible in the original count box, there is an attainable integer score threshold at most three points below it. The same grid choice is within one point when all row offsets are congruent modulo four.")),
                    Paragraph(Text("Reflection about the root row makes the permitted columns intervals. The oriented offsets have the same parity. Subtract the root offset and decompose each difference into a multiple of four and a remainder in {0, 2}. Dropping the remainders loses at most two points. In the resulting score, the one-column slice rounding bound loses at most one further point. Restoring the original offsets cannot reduce the attained grid score. When the row offsets agree modulo four, all discarded remainders vanish."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "GroupedEvenExceptionalColumn")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalGroupedScore"))
        ]));
}
