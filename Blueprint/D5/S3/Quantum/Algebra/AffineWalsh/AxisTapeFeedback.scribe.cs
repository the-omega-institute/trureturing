using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisTapeFeedbackDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recoded instruction words drive write, move, halt and state feedback on the same axis.",
        H("Driving the private head from recoded instructions"),
        Blocks(
            Paragraph(Text(
                "Place the high and low base-four digits on the two halves of axis zero. "
                + "The fixed core receives the recoded current state and the scanned symbol. "
                + "The next-state output goes straight back to the register. The low opcode "
                + "digit supplies the write symbol. Its high digit selects stay, left, right "
                + "or halt. A valid halt has low digit zero or one and next state zero. "
                + "The low digit gives the decision. A continuing instruction needs a next "
                + "state below six.")),
            Paragraph(Text(
                "Composition and halfword exchange expose the two local digits. The "
                + "four-element-field expression one plus the cube of the difference gives "
                + "a one on equality and zero otherwise. The fixed circuit multiplies equality "
                + "signals for joint conditions and adds disjoint signals.")),
            Describe.Lean(
                DescribeId.Create("action-fault-priority"),
                DeclarationHandle.Create($"{Module}.action_fault_priority"),
                H("The state fault takes priority over a malformed action"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every triple of same-axis current, next and opcode digit pairs, an "
                    + "invalid current state raises fault digit one. For a valid current "
                    + "state the circuit raises digit two on a malformed emitted instruction "
                    + "and zero on a legal instruction. The O1 latch gives fault priority over "
                    + "halt or write. A previously latched lane retains its register and "
                    + "whole tape."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("step-matches-tick"),
                DeclarationHandle.Create($"{Module}.step_matches_tick"),
                H("Every row drives the reference tape action"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every one of the six states and every tape whose current scan is a "
                    + "four-symbol word, one edge gives the same action as the reference table. "
                    + "The continuing case preserves the full split tape of the reference next "
                    + "configuration and feeds its recoded next state back into the register. "
                    + "At state five on blank, the two words are zero and one hundred ninety-three. "
                    + "The halt latches true with the input register and entire tape unchanged. "
                    + "A malformed symbol away from the head does not affect this comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bare-scan-no-fault-readout"),
                DeclarationHandle.Create($"{Module}.bare_scan_no_fault_readout"),
                H("The projected scan cannot report all symbol faults"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use state zero, an empty left list and a single cell in the right list. "
                    + "The two cell words are zero and four. O1 exposes scan modulo four, so "
                    + "the entire current input assignment is equal in the two cases. The "
                    + "reference table continues on zero and reports a symbol fault on four. "
                    + "No deterministic readout of those input words agrees with both. On the "
                    + "valid four-symbol tape domain the initial scan and every preserved scan "
                    + "agree with the reference input."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The gate counts concern the fixed directed circuit with shared subexpressions. "
                + "The recoded core uses 364 compositions and 241 halfword exchanges. The "
                + "action stage uses 83 compositions and 38 halfword exchanges. In sequence "
                + "the computational depth is bounded by 66 and the schedule needs at most "
                + "19 live nonconstant words, counting a just-produced word before releasing "
                + "its last-use inputs. The private tape supplies one scan and commits at most "
                + "one write-and-move operation per edge. The gate count leaves the loader and "
                + "numerical terminal readout as separate obligations.")))));
}
