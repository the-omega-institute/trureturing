using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerOrderedFoldDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered Fold for dyadic signed-path continuants.",
        H("Ordered Fold"),
        Blocks(
            Paragraph(Text("The zero and linear residue labels reduce to folds and determine the degrees of their continuants."))),
        []));
}
