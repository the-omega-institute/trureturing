using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SecondZagreb;

internal sealed class CompetitorLocalizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/SecondZagreb/CompetitorLocalization.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/wangnewtonwang2026secondzagreb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rayleigh and large-degree bounds for competitors.", H("Rayleigh and large-degree bounds for competitors"),
        Blocks(
            Describe.Lean(DescribeId.Create("balanced-rayleigh"), DeclarationHandle.Create(Owner + "balancedHubGraph_rayleigh_lower"),
                H("The balanced radius exceeds the spine product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For q ≥ 3 and n ≥ 10¹⁴(q + 1)², the balanced book radius is strictly greater than the floor of (n + q)²/4 plus 2n/5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("adjacent-degree-bounds"), DeclarationHandle.Create(Owner + "exists_adj_degree_bounds_of_balanced_radius_le"),
                H("A large-degree adjacent pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a connected graph of order n and cyclomatic number q ≥ 3, at the stated threshold and at least the balanced radius, there is an adjacent pair each of whose degrees is at least 49n/100 and at most 51n/100."))),
                DescribeRole.Theorem))));
}
