using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerWordEndpointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Word Endpoint for dyadic signed-path continuants.",
        H("Word Endpoint"),
        Blocks(
            Paragraph(Text("The residue exclusions and sign normalization put a large cubic candidate into the sole ordinary-fold case with nonzero diagonal defects."))),
        []));
}
