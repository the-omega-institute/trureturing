using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticResidueStructureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Residue Structure for dyadic signed-path continuants.",
        H("Quadratic Residue Structure"),
        Blocks(
            Paragraph(Text("Reference signs and prefix cancellation constrain the noncentral pairs in the two quadratic residue classes."))),
        []));
}
