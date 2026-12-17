using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSixBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The modular checker eliminates the remaining cubic class at dyadic level six.",
        H("Six Boundary"),
        Blocks(
            Paragraph(Text("The normalized remaining quadratic class at dyadic level six is covered by eight checker blocks. The compiled result feeds the uniform cubic exclusion."))),
        []));
}
