using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCorlessMatrixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The multiplicity of zero in the tridiagonal matrix is determined by the continuant degree.",
        H("Corless Matrix"),
        Blocks(
            Paragraph(Text("A diagonal conjugation gives the characteristic-polynomial identity for the paper’s matrix. Its zero-root multiplicity is the dimension minus twice the matching-polynomial degree."))),
        []));
}
