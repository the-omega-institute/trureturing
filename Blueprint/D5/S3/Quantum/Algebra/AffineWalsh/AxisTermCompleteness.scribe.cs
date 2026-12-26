using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisTermCompletenessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisTermCompleteness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed word term can compute any function that respects the three axes.",
        H("Which functions can a fixed word term compute?"),
        Blocks(
            Paragraph(Text(
                "Each axis pairs a digit in the upper half with the corresponding digit in the lower "
                + "half. Composition and halfword exchange preserve agreement on each axis. "
                + "The two digits within an axis may interact freely.")),
            Describe.Lean(
                DescribeId.Create("representable-iff-axis-local"),
                DeclarationHandle.Create($"{Module}.representable_iff_axis_local"),
                H("Axis locality characterizes representability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every finite arity and every function from tuples of words to a word, "
                        + "one term using variables, arbitrary word constants, composition and halfword "
                        + "exchange works on all assignments exactly when the following holds. "
                        + "For each axis, any two assignments that agree there on every variable "
                        + "give outputs that agree there as well.")),
                    Paragraph(Text(
                        "To build the term, tabulate each output pair by filling one axis with a row "
                        + "of input pairs and setting the other axes to zero. Locality makes this "
                        + "choice of the other digits immaterial. Applying a word to zero reads its "
                        + "lower half. Exchanging the halves first reads the upper half. These readings "
                        + "have zero multiplier, so exchanging the first reading and composing it "
                        + "with the second multiplies their digits. XOR adds digits.")),
                    Paragraph(Text(
                        "In the field of four elements, one plus the cube of a difference detects "
                        + "equality. Multiply the tests for both digits of every variable to select "
                        + "a row. At arity zero the empty product selects the unique empty row. "
                        + "Pack the three table entries for a row into a constant for each half. "
                        + "As the weighted rows are added, each axis retains its own matching entry, "
                        + "even when the three matches occur in different rows. Exchange the upper "
                        + "result and add the lower one to recover the whole word. Eliminating XOR "
                        + "from this single expression preserves its value on every assignment."))),
                DescribeRole.Theorem))));
}
