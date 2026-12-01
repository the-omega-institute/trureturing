using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class WeightedStarsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/WeightedStars";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The target cutoff restricts the number of colors in each weighted star term.",
        H("Truncation of weighted star terms"),
        Blocks(
            Describe.Lean(DescribeId.Create("finitelabelsum-weightedstar"),
                DeclarationHandle.Create(Owner + ".finiteLabelSum_weightedStar"),
                H("Expansion by the center preimage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("Each bipartition determines the center weight and the independent leaf assignments. The sum over center labels collects the weighted-star polynomials, each with the leaf-labeling factor (L−1)!."))),
                DescribeRole.Theorem))));
}
