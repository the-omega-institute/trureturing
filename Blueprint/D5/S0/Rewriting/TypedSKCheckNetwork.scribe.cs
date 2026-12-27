using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCheckNetworkDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCheckNetwork";

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The annotated SK checker has an exact single-tape control quotient of 4008 states.",
        H("The 4,008-state typed SK word checker"),
        Blocks(
            Result("compact-start", "compact_start", "The packed table starts at state zero",
                "The ordinary initial control state projects to the first state of the compact table."),
            Result("network-run", "network_run", "Compaction preserves the complete observation",
                "Every four-symbol edge out of a retained state preserves its write, movement, halt bit and successor class. This gives the original complete tape at the same budget."),
            Result("stack-to-network", "stack_to_network", "An actual stack run gives a word-tape halt",
                "The source stack execution supplies its own successful or rejecting halt. Its original compiler provides the tape budget, and the compact table preserves that execution."),
            Result("network-malformed", "network_malformed", "Malformed codes reach an ordinary rejection",
                "The whole input is checked before typing. A malformed stream emits the designated code at a budget computed from a linear stack bound."),
            Result("checker-network-total", "checker_network_total", "A finite physical budget for every raw input",
                "The actual compact table terminates with the canonical decision and result code. The stated stack bound yields a physical budget in the input length, and the terminal tape length is bounded by the input length plus twice the physical fuel."),
            Result("checker-network-observation", "checker_network_observation", "Every observed halt carries the same result",
                "At any budget, a halting observation agrees with the annotated checker for both its decision and its payload. The comparison uses a complete decoded tape."))));
}
