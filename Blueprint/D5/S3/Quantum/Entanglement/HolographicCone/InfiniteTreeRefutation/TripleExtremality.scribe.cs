using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class TripleExtremalityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The algebraic extremality calculation for three-leaf splitting.",
        H("TripleExtremality"),
        Blocks(Paragraph(Text("A distinguished old color is replaced by three colors. For zero or three new colors, use the old coarse coordinate. For one or two, use the old majority coordinate plus the distinguished singleton weight. Tight subadditivity forces each component to be additive between an old coalition and a single new color. Purity and pair additivity then force all three new singleton values to equal the component coarse singleton. The resulting dimension-independent rigidity theorem preserves exact ray uniqueness in the pure subadditivity cone. The general weighted-graph realization bridge and the complete all-N theorem are not asserted by this algebraic module.")))));
}
