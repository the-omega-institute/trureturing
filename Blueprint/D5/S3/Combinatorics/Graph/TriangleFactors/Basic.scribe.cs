using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TriangleFactors;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TriangleFactors/Basic.";
    private static readonly LibraryNoteRef MagyarMartin =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/magyarmartin2002tripartite");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangle factors and uniform independent blow-ups of simple graphs.",
        H("Triangle factors and uniform blow-ups"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("magyar-martin-triangle-factor"), DeclarationHandle.Create(Prefix + "HasTriangleFactor"),
                H("Triangle factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(MagyarMartin),
                Blocks(Paragraph(Text(
                    "A finite family of three-vertex cliques covers each vertex in exactly one member."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("magyar-martin-blow-up"), DeclarationHandle.Create(Prefix + "blowUp"),
                H("Uniform blow-up"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(MagyarMartin),
                Blocks(Paragraph(Text(
                    "Vertices are pairs of an original vertex and a clone index in Fin t. "
                    + "Pulling adjacency back along the first projection gives all edges between clones of "
                    + "adjacent vertices and keeps the clones of any one vertex independent."))),
                DescribeRole.Definition))));
}
