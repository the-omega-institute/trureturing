using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class MinCutCellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual capacities in a minimum cut cell",
        H("Residual capacities in a minimum cut cell"),
        Blocks(Paragraph(Text("Keep the support and every minimizing side fixed. A common positive scale, chosen using the finitely many positive edge weights and strict cut slacks, allows subtraction of scaled capacities while preserving the required minimizing cuts.")))));
}
