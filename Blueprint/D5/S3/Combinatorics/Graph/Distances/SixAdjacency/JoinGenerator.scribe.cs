using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class JoinGeneratorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Feasibility and forced vertices in the join.",
        H("Feasibility and forced vertices in the join"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-feasible-block-join"),
                DeclarationHandle.Create(Owner + "join_univ_generator"),
                H("The full join is a generator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For four-point transverse blocks meeting pairwise in at most one point, the full join is a "
                    + "six-adjacency generator. The old vertices distinguish old pairs. Every base vertex has at "
                    + "least five base nonneighbors, which distinguish it from the apex together with the apex "
                    + "itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-adjacency-all-join-vertices"),
                DeclarationHandle.Create(Owner + "join_generator_eq_univ"),
                H("Every join vertex is forced"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the base is nonempty and each block has four points, every six-adjacency generator of the "
                    + "join contains the full vertex set. The apex and block pairs force the block vertices and all "
                    + "covered points. An uncovered point has exactly five base nonneighbors, so its pair with the "
                    + "apex forces that point and the apex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-adjacency-block-excess"),
                DeclarationHandle.Create(Owner + "adim_excess_lower_bound"),
                H("Excess from the block count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonempty base with four-point transverse blocks meeting pairwise in at most one point, "
                    + "the join excess is at least the number of blocks plus one. The base has a generator of size "
                    + "nine times the number of copies. The join dimension is its order."))),
                DescribeRole.Theorem)),
        []));
}
