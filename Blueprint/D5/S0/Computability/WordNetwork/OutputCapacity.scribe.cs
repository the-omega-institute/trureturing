using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class OutputCapacityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/OutputCapacity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite explicit tape bound limits the number of distinguishable terminal outputs.",
        H("Output capacity of bounded word tapes"),
        Blocks(
            Theorem("bounded_tape_card", "Count all legal stored tapes",
                "For each permitted length n, concatenate the left and right lists in their stored order. "
                + "A split index from zero through n recovers both lists. The right list can be empty, "
                + "which places the head over an implicit blank. There are four choices at each "
                + "stored cell, including an explicit blank. Thus length n gives (n + 1) times "
                + "four to the power n tapes. Sum over lengths through the capacity limit. "
                + "Capacities zero and one give one and nine tapes."),
            Theorem("faithful_capacity", "Distinct required outputs force distinct observations",
                "A decoder reads the tape and its optional visible label. If two runs return the "
                + "same observation, the decoder must return the same output. A family of distinct "
                + "outputs therefore gives an equally large family of terminal observations. "
                + "The number of possible tape observations is multiplied by the number of readable "
                + "labels. The ordinary word-network halt returns a Boolean and a tape. There is no "
                + "state number, absolute head address or clock in that observation. A fixed decoder "
                + "may use shared read-only data. Per-run additional data belongs in the observation "
                + "or must be held fixed for the family being counted."),
            Theorem("canonical_bit_capacity", "One represented cell per output bit",
                "The canonical bit-prefix decoder reads consecutive bits beginning at the head. "
                + "Every bit in the output needs a stored cell on the right. The original input "
                + "layout already realizes each length n word with exactly n cells. Hence a capacity "
                + "below n cannot return those words and peak size must also reach n. This "
                + "conclusion allows input to remain in place. Extra work cells and host memory "
                + "require their own measurements. The empty tape and tapes whose only stored "
                + "cell is a blank all return the same empty bit prefix."),
            Paragraph(Text(
                "For the annotated SK checker, the raw input starts at one cell per bit. "
                + "For the evaluator, the five-register home layout adds a left blank and six "
                + "separators. Its control quotient preserves the complete physical terminal tape. "
                + "The same two-cell-per-tick growth bound therefore gives respective upper bounds "
                + "of input length plus twice the fuel, and that quantity plus seven. In the "
                + "typed family whose context consists of atom n and whose term is variable zero, "
                + "the checker's result frame has n plus five bits. The evaluator returns the "
                + "same term with the context in an n plus fourteen bit frame. These are lower "
                + "bounds on each machine's explicit terminal tape and peak size. The unconditional "
                + "two-cell growth allowance is conservative. For a valid initial configuration, "
                + "the head-local transition bound counts at most fuel minus one successful "
                + "moves before halt, allowing one additional cell for positive movement from "
                + "an initially empty tape.")))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("word-output-capacity-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
