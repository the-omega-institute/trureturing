using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ModularEdgeColoring;

internal sealed class RegularMatchingsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Regular padding and equal-size matchings",
        H("Regular padding and equal-size matchings"),
        Blocks(
            Describe.Lean(DescribeId.Create("regularmatchings-1-exists-projected-matchings"),
                DeclarationHandle.Create(Owner + "exists_projected_matchings"), H("Decomposition into equal-size partial matchings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Pad the matrix with new rows and columns, giving every line sum d and keeping the block at new rows and new columns zero. Hall's theorem supplies a perfect matching in the positive support, which can be removed and the construction repeated. The zero block forces each matching to contain exactly k original pairs. The projected matchings recover every entry, and a row of weight d occurs in every matching."))),
                DescribeRole.Theorem)
        ),
        [
        ]));
}
