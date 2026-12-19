using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class GraphReconstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual suppressed strands determine the original simple graph up to isomorphism.",
        H("Reconstruction from the normalized tricyclic core"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-normalized-realization"),
                DeclarationHandle.Create(Prefix + "exists_normalized_realization"),
                H("Every admissible tricyclic graph has a normalized realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite connected simple graph with minimum degree at least two and two more edges than vertices, there is a classified row and a labeling of its actual strands whose lengths meet the row's normalized lower bounds. Expanding that labeled row recovers the graph up to isomorphism.")),
                    Paragraph(Text("The map sends branches to their classified labels and interior vertices to their positions on the matched strands. Reversing a strand reverses its interior coordinates. The exact subdivision edge slots carry adjacency in both directions."))), DescribeRole.Theorem))));
}
