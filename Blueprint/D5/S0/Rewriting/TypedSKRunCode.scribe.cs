using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKRunCodeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKRunCode";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Numerical programs for bounded SK word network runs",
        H("Numerical programs for bounded SK word network runs"),
        Blocks(
            Paragraph(Text("For a fixed target the program is generated from its four-symbol table. "
                + "A number represents a state and two lists of tape cells, nearest first on each side. "
                + "Each list stores its length. An empty list supplies a blank at the head, "
                + "and a stored blank takes its own cell. "
                + "The input frame supplies both the bit width and the source fuel. The bit format "
                + "loads the first input bit at the head. The register format starts on a separator, "
                + "with the bits in register zero and the other registers empty.")),
            Describe.Lean(DescribeId.Create("run-code-eval"),
                DeclarationHandle.Create($"{Module}.compile_eval"),
                H("The numerical program returns the full bounded result"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every raw bitstring and natural fuel, the same program "
                    + "returns the encoding of the target's readout. A state fault has priority "
                    + "over a symbol fault. The result uses at most the supplied number of source "
                    + "ticks and retains the first terminal outcome. On a halt with two valid tape "
                    + "sides, it returns the decision and full right-hand bit prefix. An invalid "
                    + "tape returns the unreadable-tape error."))),
                DescribeRole.Theorem),
            Paragraph(Text("Instantiating the target with the 4008-state checker yields one fixed "
                + "program for all its inputs. The six-state interpreter's translation takes this "
                + "syntax. The fuel in the input frame counts source ticks. "
                + "The interpreter has its own execution budget and a separate tape encoding.")))));
}
