using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WickTreeRoutingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The balanced exterior data fix the internal momenta of a trivalent contraction tree.",
        H("Momentum routing in a contraction tree"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wick-tree-routing"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WickTreeRouting.wick_tree_routing"),
                H("Unique routing and sharp cutoff radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Root the trivalent tree at a distinguished exterior edge. The remaining exterior momenta label its binary leaves. If all exterior momenta balance, summing children toward the root constructs the unique assignment that satisfies vertex conservation and the distinguished exterior equation.")),
                    Paragraph(Text("For each branch, descending from the root constructs the list of exterior momenta on the other shore of its cut. The two sums are opposites. If every exterior norm is at most M, either shore bounds the same internal norm. The smaller shore has at most the integer part of N/2 of the N exterior edges. At every even N of at least four a real-line assignment with opposite equal exterior labels on the two shores attains this bound.")),
                    Paragraph(Text("In a highest-degree Wick contraction the internal labels do not require additional summation. The corresponding tree term stabilizes under a hard cutoff once its exterior and forced internal modes are contained. A separate zero-mode rule still applies to the underlying model."))),
                DescribeRole.Theorem)
        ), []));
}
