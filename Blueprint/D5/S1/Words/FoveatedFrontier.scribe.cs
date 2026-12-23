using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class FoveatedFrontierDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Words/FoveatedFrontier";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single focus path retains its siblings at each depth and its final focal leaf.",
        H("Finite focused frontiers and exact re-centering"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frontier-count"),
                DeclarationHandle.Create(Gid + ".frontier_card"),
                H("Counting one-leaf and full-branch frontiers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At each visited depth the branch alphabet has one selected child. "
                    + "Removing it leaves the reduced alphabet. The disjoint union of "
                    + "those sibling sets and the remaining focal leaf gives a linear "
                    + "count. Allowing every child independently gives the full exponential "
                    + "leaf count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("recenter-focus"),
                DeclarationHandle.Create(Gid + ".recenter_focus"),
                H("The XOR chart sends the selected focus to the aperture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "XOR with the difference between source and aperture twice is the "
                    + "identity. At the source, the two source words cancel and leave the "
                    + "aperture. The equivalence restricts to the two peripheral complements."))),
                DescribeRole.Theorem))));
}
