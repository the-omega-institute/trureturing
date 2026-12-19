using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class MUBCommonRawLoopObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orientation of actual common-frame Bargmann transport",
        H("Orientation of actual common-frame Bargmann transport"), Blocks(
            Describe.Lean(DescribeId.Create("mub-stripe-raw-bargmann-orientation"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.actual_trace_orientation_controls_transport"),
                H("A literal raw transport loop is real exactly when its Bargmann signs agree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For actual spinors with common positive trace real part and a common strictly smaller nonzero imaginary magnitude, the aligned sign patterns, and only those patterns, make the cyclic loop real. A common frame has not yet been proved to supply these hypotheses or the stripe rank matching."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-stripe-raw-bargmann-flat-small-imaginary"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.flat_product_magnitude"),
                H("A strict flat Born product bounds the imaginary magnitude"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Real part one quarter and squared modulus strictly below one eighth imply imaginary magnitude below one quarter."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-stripe-two-real-cyclic-loops-rigidity"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.two_real_line_loops_force_trace_equality"),
                H("Two real cyclic readouts force the three traces to agree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The imaginary parts may have unequal magnitudes. A common positive real part and the strict sector suffice. Independent derivation of the real readouts from the full physical stripe is not claimed."))), DescribeRole.Theorem))));
}
