using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticCountingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Counting for dyadic signed-path continuants.",
        H("Quadratic Counting"),
        Blocks(
            Paragraph(Text("The zero label and the two quadratic labels give disjoint subtypes. The count follows once pair cancellation is forced throughout the remaining quadratic subtype."))),
        []));
}
