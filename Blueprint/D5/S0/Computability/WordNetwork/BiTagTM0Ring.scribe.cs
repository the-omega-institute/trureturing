using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagTM0RingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagTM0Ring.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit finite tables for clockwise simulation of TM0 tape operations.",
        H("Simulating the native tape by a finite ring"),
        Blocks(
            Paragraph(Text("Represent the head and both blank-extended sides separately, with each side beginning at the nearest neighbor. Encode this tape on an oriented ring, with boundary markers that allow either side to grow when the head moves into an implicit blank. A synchronized ring carries the native control label.")),
            Theorem("resume_step_budget", "Resume after one native instruction",
                "For any native transition that writes or moves, a positive number of ring turns "
                + "resumes at the next label with the exact tape update. The bound is twice the sum of "
                + "both side lengths and three, plus one. An empty side supplies a new blank when the "
                + "head moves into it, so the bound includes both directions of tape growth."),
            Theorem("decode_halt", "The terminal ring determines the complete tape",
                "The decoder recovers the head and the two finite side lists from the emitted "
                + "terminal ring. In particular, two terminal rings coincide only when these complete "
                + "tape representatives coincide."),
            Theorem("table_halt_output", "Read a returned table execution",
                "For any finite numbered source, starting label, tape and fuel, a returned clockwise "
                + "configuration determines a native halted tape. Decoding that configuration gives the "
                + "same tape."),
            Theorem("table_halts_iff", "The complete tape at termination",
                "A native halt with a given final tape is equivalent to the existence of a finite "
                + "clockwise run whose terminal configuration decodes to that tape. The equivalence "
                + "quantifies the whole finite tape representative, including its head."),
            Theorem("table_halt_budget", "A bound for the clockwise execution",
                "Given a native halting trace of length steps and a starting tape with cells explicit "
                + "positions, multiply steps by one plus twice the sum of cells, steps and two, "
                + "then add one to obtain turns. There is a returning clockwise execution with fuel "
                + "at most turns times (cells plus turns plus four), plus one. Its decoded tape is the given native "
                + "output."),
            Theorem("source_eval_iff", "Recover the original partial tape evaluation",
                "For a numbered machine started at its default label on the numbered input, "
                + "membership of the inclusive right tape in its native partial evaluation is "
                + "equivalent to a finite source run followed by terminal-word and ring decoding, with "
                + "the required right tape. The source step must satisfy the rules of the compiled "
                + "clockwise table. The right tape includes the head and is interpreted with trailing "
                + "blank equivalence."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagtm0ring-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
