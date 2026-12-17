using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicUniformDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Uniform for dyadic signed-path continuants.",
        H("Cubic Uniform"),
        Blocks(
            Paragraph(Text("The row obstruction excludes all four cubic residue labels in the large cases. The constant labels have degree at most two, leaving the two quadratic labels."))),
        []));
}
