using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class BiTagSixStateUniversalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every six-state word or circuit halt bounds the first source budget for its complete payload and numerical value.",
        H("The first source budget behind a six-state halt"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("word-halt-value"), DeclarationHandle.Create($"{Module}.word_halt_value"),
                H("From the complete halted tape to the least source budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The original two-sided loader installs the fixed production table and query. "
                        + "For every program and input, the word table and the shared-exchange circuit agree on "
                        + "the complete result at every tick budget. The partial computation is defined exactly "
                        + "when the table halts, without any premise on the decoder. For each natural number, "
                        + "membership in that computation is equivalent to a true halt reading that number, "
                        + "both for the table and for the circuit.")),
                    Paragraph(Text("Any halt by either implementation within t ticks has decision true. "
                        + "The returned tape decodes to a terminal tag and letters. The ring and inclusive "
                        + "native tape give the same numerical result as the partial computation. "
                        + "There is a first source budget b between one and t. Below b the source and its "
                        + "native readout both return none. From b onward they return that exact payload "
                        + "and the same native tape, respectively.")),
                    Paragraph(Text("The count includes the terminal source call. Each continuing call "
                        + "consumes a positive synchronized machine prefix that cannot halt. Subtracting its "
                        + "length from the tick budget pays for adding one source call. The bound runs "
                        + "from a machine halt to a source budget and allows unused ticks."))),
                DescribeRole.Theorem))));
}
