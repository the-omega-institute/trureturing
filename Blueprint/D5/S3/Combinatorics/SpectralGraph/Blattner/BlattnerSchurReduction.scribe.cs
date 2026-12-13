using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSchurReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schur Reduction for dyadic signed-path continuants.",
        H("Schur Reduction"),
        Blocks(
            Paragraph(Text("The concrete Schur expansion controls the odd-defect count in the remaining quadratic label."))),
        []));
}
