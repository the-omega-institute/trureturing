using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticFoldDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Fold for dyadic signed-path continuants.",
        H("Quadratic Fold"),
        Blocks(
            Paragraph(Text("Modular polynomial identities and the ordinary fold resolve the zero-defect case and organize the remaining quadratic label."))),
        []));
}
