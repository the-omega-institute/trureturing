using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty;

internal sealed class ResolutionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strictly positive seven-party extreme ray has no finite tree realization.",
        H("Resolution"),
        Blocks(Paragraph(Text("Split the two occurrences of color E in the ER111 four-cycle graph into separate colors. Exact kernel checks establish its integer graph entropies and nowhere-zero property. A certificate with 126 independent tight subadditivity equations proves exact extremality. Merging the split colors recovers ER111, so the color-coarsening theorem transfers its finite-tree obstruction.")))));
}
