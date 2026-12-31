using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class ResourceBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/ResourceBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Word-network budgets distinguish the cost of loading a tape from the cost of running it.",
        H("Resource bounds for a growing word tape"),
        Blocks(
            Theorem("halt_cost", "First halt and peak tape size",
                "Each continuing tick scans and writes one tape cell. The halt scans without writing. "
                + "If the run stops after w writes, the first sufficient budget is w + 1. "
                + "The explicit two-sided tape never shrinks, so the terminal size is the exact "
                + "peak. It is at most the starting size plus w, with one extra cell allowed "
                + "when the initially empty tape takes a continuing step."),
            Theorem("length_fuel_iff", "Least sufficient budget at a fixed input length",
                "Enumerate the bit strings of the given length and keep those admitted by the "
                + "domain predicate. If every loaded configuration returns, incremental search "
                + "finds the least budget that reaches a halt for them all. An empty domain costs zero "
                + "ticks. Faults and exhaustion never count as halts. This search requires "
                + "totality on the declared length class."),
            Theorem("load_program_cells", "Cells occupied by the left-hand production table",
                "For q letters and h tags the loader lays out q times (h - 1) mixed rules. "
                + "Each rule's tag prefix alone occupies at least 12q cells. The product "
                + "is a lower bound on the initial left tape. The two copies of the A rules, "
                + "separators, optional spacers, and input data add their own cells."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("word-network-resources-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
