using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicFoldExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace arithmetic and root bounds exclude the remaining cubic ordinary fold.",
        H("Cubic Fold Exclusion"),
        Blocks(
            Paragraph(Text("The trace congruence, divisibility of the cubic coefficient and root bounds force that coefficient to vanish, excluding cubic degree."))),
        []));
}
