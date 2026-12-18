using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class BoundedWidthClassTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded ordinary class width gives sharp p-power norm stabilization",
        H("Bounded ordinary class width gives sharp p-power norm stabilization"), Blocks(
            Describe.Lean(DescribeId.Create("wss-width-compensates-digit"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.width_compensates"),
                H("Every extra coefficient valuation digit costs a full nilpotent block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the width r lies below p to the s plus one and the kth term index is divisible by p to the a, then the power k minus one covers r times the positive part of a minus s. No subcritical-width assumption is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-width-all-trace-precision"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.whole_trace_precision"),
                H("The full ordinary trace lands at the precision predicted by the width"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A block of r powers of the rotation minus identity gains one p-digit. The exact binomial identity supplies the coefficient valuation bound. Combining them term by term makes the trace a p to the j minus s multiple, with no assumption about cancellation between coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-width-norm-precision"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_precision_core"),
                H("The ordinary norm preserves the full p-power truncation after the sharp delay"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given the arithmetic norm quotient by the indicated trace, surjectivity and the trace precision give the exact pullback criterion for divisibility by any p-power of height h at j at least h plus s. In the actual tower norm commutes with reflection. An abstract cyclic signed monomial model meets the ordinary genus requirement and fails one level earlier; it is not a realized number field."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-width-stop-minus-growth"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_stops_if_lower_exponent"),
                H("A finite p-primary group cannot hide a new digit beyond a vanished one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the exact truncation already sees that the lower exponent divides the preceding p-power, finite p-primary nilpotence forces the entire upper exponent to divide it as well. Applied separately to the actual reflection-minus ordinary groups, this gives a stopping test at one unsaturated rank layer. The ordinary even genus still grows, and no WSS prime or candidate is asserted."))), DescribeRole.Theorem))));
}
