using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSmallBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A modular checker eliminates cubic continuants at the first two sizes.",
        H("Small Boundary"),
        Blocks(
            Paragraph(Text("For dyadic levels four and five, decoded residue classes reduce the cubic question to a finite modular checker with a kernel-checked reduction."))),
        []));
}
