using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class WeightedConvolutionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-weight recurrence counts finite multiplicity configurations by their total edges and vertices.",
        H("Weighted convolution"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-multiplicity-le-edges"),
                DeclarationHandle.Create(Prefix + "multiplicity_le_edges"),
                H("Multiplicity le edges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If all edge weights are positive, every coordinate of a configuration with edge weight e is bounded by e."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-finite-configurations"),
                DeclarationHandle.Create(Prefix + "finite_configurations"),
                H("Finite configurations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Positive edge weights ensure the configurations at any prescribed edge and vertex weight form a finite type."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-coefficient-eq-card"),
                DeclarationHandle.Create(Prefix + "coefficient_eq_card"),
                H("Coefficient eq card"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The recursively defined coefficient counts all multiplicity configurations of the given exact edge and vertex weights, when the edge weights are positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-cumulative-eq-card"),
                DeclarationHandle.Create(Prefix + "cumulative_eq_card"),
                H("Cumulative eq card"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cumulative coefficient counts configurations with the given edge weight and vertex weight at most the specified bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-configurations"),
                DeclarationHandle.Create(Prefix + "Configurations"),
                H("Configurations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiplicity coordinates with the prescribed edge and vertex sums."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-coefficient"),
                DeclarationHandle.Create(Prefix + "coefficient"),
                H("Coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The recursive count formed by summing over multiplicities of the first weight and recursing on the remaining weights."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedconvolution-cumulative"),
                DeclarationHandle.Create(Prefix + "cumulative"),
                H("Cumulative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of coefficients through the specified vertex order."))), DescribeRole.Definition)),
        []));
}
