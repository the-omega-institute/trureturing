using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SecondZagreb;

internal sealed class BookModelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/wangnewtonwang2026secondzagreb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The degree-product matrix and balanced book.", H("The degree-product matrix and balanced book"),
        Blocks(
            Describe.Lean(DescribeId.Create("zagreb-matrix"), DeclarationHandle.Create(Owner + "zagreb"),
                H("Second Zagreb matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite simple graph, the matrix has entry d(u)d(v) on adjacent vertex pairs and zero elsewhere."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("spectral-radius"), DeclarationHandle.Create(Owner + "zagrebRadius"),
                H("Second Zagreb spectral radius"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The radius uses the complex spectrum of the real degree-product matrix and takes its real value."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cyclomatic-number"), DeclarationHandle.Create(Owner + "graphExcess"),
                H("Cyclomatic number on connected graphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The integer edge count minus the vertex count plus one is the cyclomatic number for a connected graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("balanced-book"), DeclarationHandle.Create(Owner + "balancedHubGraph"),
                H("The balanced book"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For n ≥ q + 2, join the two spine vertices to each of q independent common neighbours. Add the spine edge and give the two vertices the ceiling and floor halves of the remaining n − q − 2 leaves."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("book-feasibility"), DeclarationHandle.Create(Owner + "balancedHubGraph_feasible"),
                H("Feasibility of the balanced book"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For all natural n and q with q + 2 ≤ n, the balanced book has exactly n vertices, is connected, and has cyclomatic number q."))),
                DescribeRole.Theorem))));
}
