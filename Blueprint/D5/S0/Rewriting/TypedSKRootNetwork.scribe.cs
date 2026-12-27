using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKRootNetworkDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKRootNetwork";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A checked control quotient preserves every tape step of a selected SK rewrite.",
        H("A word network for the selected redex"),
        Blocks(
            Paragraph(Text("The stack controller starts at the home tape of the five "
                + "registers. Its finite control has 16,806 encoded slots. From the "
                + "initial state, the four-symbol transition closure has 4,226 states. "
                + "The certificate assigns these states to 3,110 classes and selects "
                + "a representative of each class.")),
            Paragraph(Text("For each retained state the check covers a blank, both "
                + "bits and a separator. A halt must keep its decision. A move must "
                + "keep the written symbol and direction, and its successor must be "
                + "in the domain and in the same class as the representative's "
                + "successor. The word table has 12,440 entries of two words each.")),
            Describe.Lean(
                DescribeId.Create("network-run"),
                DeclarationHandle.Create($"{Module}.network_run"),
                H("Exact fuel agreement and a sufficient budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every structural K or S redex with enclosing "
                    + "bits, the loader derives the initial registers and home tape from "
                    + "the redex and encodes the tape for the network. At every physical "
                    + "fuel, the network matches the original controller started on that "
                    + "home tape, including exhaustion, the halting decision and the word "
                    + "encoding of the entire final tape. At or above the stack simulation "
                    + "budget for the redex, the network halts successfully and the "
                    + "returned head exposes the contracted stream."))),
                DescribeRole.Theorem))));
}
