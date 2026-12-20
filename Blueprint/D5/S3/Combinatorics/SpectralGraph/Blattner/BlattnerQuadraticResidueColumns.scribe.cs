using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticResidueColumnsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Residue Columns for dyadic signed-path continuants.",
        H("Quadratic Residue Columns"),
        Blocks(
            Paragraph(Text("Explicit columns and prefix recurrences control the two labels whose quadratic coefficient is nonzero modulo four."))),
        []));
}
