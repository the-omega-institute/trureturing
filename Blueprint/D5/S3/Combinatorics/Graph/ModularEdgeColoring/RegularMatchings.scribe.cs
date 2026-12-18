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
                    Paragraph(Text("If d is zero, the nonnegative entries sum to zero and the empty family recovers the zero matrix. For positive d, the total weight and the line caps imply that each side has at least k vertices. Pad the matrix with new rows and columns so that every line sums to d and the block between new rows and new columns is zero. Repeatedly applying Hall's theorem to the positive support gives perfect matchings, each with exactly k original pairs. Their projections recover every entry. Each original row or column of weight d has zero deficit and occurs in every projected matching."))),
                DescribeRole.Theorem)
        ),
        [
        ]));
}
