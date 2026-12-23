using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.UMEL;

internal sealed class ShellabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cover labels and lower Whitney matrices of bounded graded posets.",
        H("Cover labels, shellability and lower Whitney counts"),
        Blocks(
            Paragraph(Text(
                "An EL labeling has one weakly rising saturated chain per closed interval, with a lexicographically least label word. UMEL adds rank-uniform widths and descent counts and weakly increasing descent counts in outgoing label order. Width counts covers with a fixed label. Descent counts use distinct strictly smaller labels above the next vertex.")),
            Paragraph(Text(
                "In the lower Whitney matrix, row i and column j record the number of rank-j elements at or below an element of rank i. The counts are constant on each rank. Total nonnegativity tests all square minors with the row and column lists each taken in increasing rank order.")))));
}
