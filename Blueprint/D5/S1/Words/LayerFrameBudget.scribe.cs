using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class LayerFrameBudgetDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Words/LayerFrameBudget";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every complete octant frame uses three bit addresses. Every complete shell uses six.",
        H("Exact capacity of a finite frame window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frame-budget"),
                DeclarationHandle.Create(Gid + ".frame_budget"),
                H("A uniform frame allocation fits exactly under its bit budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An address is determined by a layer, a frame number in that layer and a coordinate "
                    + "within the frame. An injection requires space for every such address. The "
                    + "allocation uses every position of the window exactly when the width is a "
                    + "multiple of three and its frame capacity equals the layer count times the horizon."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complete-shell-capacity"),
                DeclarationHandle.Create(Gid + ".complete_shell_capacity"),
                H("The complete shell count is capped by the available shells and bit capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A shell fits only if six of the available bit positions can be allocated to it. "
                    + "The retained count is the smaller of the number of shells and the complete "
                    + "groups of six in the window. Once all shells fit, no source-shell bits remain unread."))),
                DescribeRole.Theorem))));
}
