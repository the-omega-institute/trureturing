using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class FoveatedFrontierDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Words/FoveatedFrontier";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each full leaf projects to its first peripheral branch or to the focal leaf.",
        H("Finite focused frontiers and exact re-centering"),
        Blocks(
            Theorem("frontier-count", "frontier_card", "Counting the frontier and the full tree",
                "Each depth contributes one slot for every child other than the focus child. "
                + "The focal leaf contributes one further slot. The full words choose one "
                + "child independently at each depth."),
            Theorem("projection-focus-iff", "projection_focus_iff",
                "The entire matching word reaches the focal leaf",
                "A word projects to the focus exactly when every coordinate agrees with "
                + "the focus path."),
            Theorem("projection-peripheral-iff", "projection_peripheral_iff",
                "The matching prefix and first divergence determine the summary",
                "A peripheral branch at depth d with child c represents exactly the words "
                + "that agree with the focus before d and take child c at d. The projection "
                + "chooses the least index where the two words differ."),
            Theorem("projection-surjective", "projection_surjective",
                "Every summary is reached by an actual full word",
                "The focus word reaches the focal summary. A peripheral summary is reached "
                + "by changing the focus at its selected depth to its selected child."),
            Theorem("focus-fiber-card", "focus_fiber_card", "The focal fiber has one word",
                "The projection characterization makes the focal fiber a singleton."),
            Theorem("peripheral-fiber-card", "peripheral_fiber_card",
                "The unread suffix parametrizes each peripheral fiber",
                "Read the coordinates after the first divergence. To invert that operation, "
                + "put back the matching focus prefix and the selected differing child. "
                + "The number of choices is the alphabet size to the length of that suffix."),
            Theorem("projection-range-card", "projection_range_card",
                "An alphabet of q plus one children realizes qK plus one summaries at depth K",
                "The realized summaries are in bijection with the entire frontier. The "
                + "first-divergence partition therefore attains the frontier count."),
            Theorem("recenter-focus", "recenter_focus", "The XOR chart sends the focus to the aperture",
                "XOR with the difference between source and aperture twice is the identity. "
                + "At the source, the two source words cancel and leave the aperture."))));

    private static DocumentBlock.Describe Theorem(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Gid + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
