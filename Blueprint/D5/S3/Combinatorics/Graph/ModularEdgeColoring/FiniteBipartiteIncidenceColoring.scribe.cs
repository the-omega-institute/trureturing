using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ModularEdgeColoring;

internal sealed class FiniteBipartiteIncidenceColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ModularEdgeColoring/FiniteBipartiteIncidenceColoring.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "FiniteBipartiteIncidenceColoring", H("Finite bipartite incidence edge coloring via exact matching decomposition"), Blocks(
            Paragraph(Text("A finite bipartite incidence graph with degree at most d admits an exact proper edge coloring by d colors. The proof pads its integral incidence matrix by a single disconnected dummy row and column, choosing one nonnegative dummy multiplicity to make the total divisible by d. Existing projected matching decomposition gives actual finite matching classes with exact original multiplicities; selecting a class for each true original cell gives the proper edge coloring.")),
            Describe.Lean(DescribeId.Create("incidence-matrix"), DeclarationHandle.Create(Prefix + "incidenceMatrix"),
                H("incidence matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact incidence matrix in the finite incidence matching decomposition."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("row-degree"), DeclarationHandle.Create(Prefix + "rowDegree"),
                H("row degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact row degree in the finite incidence matching decomposition."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("col-degree"), DeclarationHandle.Create(Prefix + "colDegree"),
                H("col degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact col degree in the finite incidence matching decomposition."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("incidence-row-sum"), DeclarationHandle.Create(Prefix + "incidence_row_sum"),
                H("incidence row sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact incidence row sum in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("incidence-col-sum"), DeclarationHandle.Create(Prefix + "incidence_col_sum"),
                H("incidence col sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact incidence col sum in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("incidence-total"), DeclarationHandle.Create(Prefix + "incidence_total"),
                H("incidence total"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact incidence total in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("padded-incidence"), DeclarationHandle.Create(Prefix + "paddedIncidence"),
                H("padded incidence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact padded incidence in the finite incidence matching decomposition."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("padded-row"), DeclarationHandle.Create(Prefix + "padded_row"),
                H("padded row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact padded row in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("padded-col"), DeclarationHandle.Create(Prefix + "padded_col"),
                H("padded col"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact padded col in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("padded-total"), DeclarationHandle.Create(Prefix + "padded_total"),
                H("padded total"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact padded total in the finite incidence matching decomposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-bipartite-incidence-coloring"), DeclarationHandle.Create(Prefix + "finite_bipartite_incidence_coloring"),
                H("finite bipartite incidence coloring"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact finite bipartite incidence coloring in the finite incidence matching decomposition."))), DescribeRole.Theorem))));
}
