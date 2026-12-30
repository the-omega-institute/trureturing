using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class HeadReadLatencyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/HeadReadLatency";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A distant input cell cannot affect an earlier single-head termination decision.",
        H("Time needed to read a distant input cell"),
        Blocks(
            Theorem("observation_eq", "Equal observations before a distant scan",
                "Compare configurations of the same deterministic word-tape program and with "
                + "the same control state. The left side is indexed from one and the right side "
                + "from zero at the head. Every cell strictly nearer than the tick budget has the "
                + "same symbol on both tapes, with unrepresented cells read as blank. Each tick "
                + "scans before writing and moving by at most one cell. The shared neighborhood "
                + "can shrink by at most one cell per step. The two bounded observations agree "
                + "on exhaustion, the fault label or the halting decision. This port exposes no "
                + "terminal tape cells."),
            Theorem("checker_tail_latency", "An unbounded family for the 4008-state checker",
                "Use a context with an identity-shaped arrow, its atomic argument type, and a third "
                + "atom with unary name n. The two inputs encode an application with opposite lookup "
                + "orders. The first input is accepted and the second rejected. They each occupy "
                + "n plus 43 cells and first differ at index n plus 34. Neither halts or faults "
                + "within n plus 34 ticks. Each therefore needs at least input length minus eight "
                + "ticks, including the decisive scan. The count starts after the ordinary bit "
                + "loader and excludes any external pass over the output."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
