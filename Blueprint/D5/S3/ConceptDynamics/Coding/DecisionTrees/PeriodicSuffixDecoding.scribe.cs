using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class PeriodicSuffixDecodingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A stopped word with a periodic prefix admits exact next-symbol decoding from a trailing window above a sharp threshold.",
        H("Trailing Windows at a First Periodic Deviation"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodic-suffix-window"),
                DeclarationHandle.Create(Owner + "window"), H("Window at the current position"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The window contains the last k letters up to and including the current position, in chronological order. When fewer than k letters have arrived, it contains the whole prefix. A decoder sees the list and receives no position label."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("periodic-suffix-next"),
                DeclarationHandle.Create(Owner + "next"), H("Next symbol or stop"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The target is the next letter before the terminal position t and a distinguished stop value at t."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("periodic-suffix-phase"),
                DeclarationHandle.Create(Owner + "phase"), H("Cyclic reference word"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cycle value is selected by the position modulo the positive period p."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("periodic-suffix-exact"),
                DeclarationHandle.Create(Owner + "exact_window"), H("Exact minimum window length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose all p phase symbols are distinct, p + 2 ≤ r ≤ t ≤ 2r − p, and the word equals the cycle at positions one through r. If r < t, position r + 1 is the first deviation. A single decoder works at every position from two through t exactly when k ≥ r − p + 1.")),
                    Paragraph(Text("At k ≤ r − p, the windows ending at r − p and r are the same. The earlier next letter is the cyclic value for position r + 1. The later target is the deviation at r + 1 or the stop value when r = t.")),
                    Paragraph(Text("At k ≥ r − p + 1, equally long windows at distinct positions must both have full length. Their starts lie within the periodic prefix. An equal first letter forces equal phase, so their starts are at least p positions apart. The later window must reach the first possible deviation. If it exists, the aligned position in the earlier window is still in the periodic prefix and prevents equality. If the word ends at r, the later window cannot reach past r. Thus every observed window identifies its position and determines its target."))),
                DescribeRole.Theorem))));
}
