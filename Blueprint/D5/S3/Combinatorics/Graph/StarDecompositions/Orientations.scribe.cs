using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class OrientationsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.";
    private static readonly LibraryNoteRef Lee =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lee2026stardecomposition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tail assignments and star partitions.", H("Tail assignments and star partitions"), Blocks(
            Describe.Lean(DescribeId.Create("star-orientations-1"),
                DeclarationHandle.Create(Prefix + "StarDecomposition"),
                H("Star decomposition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Lee),
                Blocks(Paragraph(Text("Each star has a center and either k or k+1 slots. An equivalence sends the disjoint union of slots to the graph edges, with each assigned edge incident to its center. Simplicity of the graph gives distinct leaves at each center."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("star-orientations-2"),
                DeclarationHandle.Create(Prefix + "exists_orientation_capacity_iff"),
                H("Capacities for assigning edge tails"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite simple graph and vertex capacities, an orientation respecting all capacities exists exactly when every induced vertex subset contains at most the sum of its capacities in edges. Finite Hall matches each edge to an incident capacity slot."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-orientations-3"),
                DeclarationHandle.Create(Prefix + "exists_orientation_outdegree_iff"),
                H("Prescribed outdegrees"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the proposed outdegrees sum to the edge count, the induced-set inequalities are equivalent to the existence of an orientation with exactly those outdegrees. Every matched edge consumes one capacity slot, so equality of totals saturates the slots."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-orientations-4"),
                DeclarationHandle.Create(Prefix + "starDecomposition_iff_orientation"),
                H("Orientation characterization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Lee),
                Blocks(Paragraph(Text("Lee’s Lemma 3.1 states that a star decomposition exists exactly when an orientation assigns each vertex an outdegree of the form a k + b (k+1) for nonnegative integers a and b. Stars orient their edges away from their centers. In the reverse direction, biject each tail fiber with the disjoint union of the star slots at that vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-orientations-5"),
                DeclarationHandle.Create(Prefix + "starDecomposition_completeBipartite"),
                H("Complete bipartite case"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k at least four and part sizes a and b with b at most a, a+b at least k squared minus one suffices. Cyclic allocation distributes prescribed row counts evenly across the other part while giving each row distinct neighbors."))),
                DescribeRole.Theorem))));
}
