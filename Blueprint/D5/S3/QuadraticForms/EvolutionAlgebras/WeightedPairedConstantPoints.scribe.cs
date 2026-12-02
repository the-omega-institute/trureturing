using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedConstantPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.";
    private const string Digest = "Idempotent partitions describe weighted paired automorphisms over rings.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Idempotent partitions for weighted paired automorphisms"),
        Blocks(
            Paragraph(Text("Assume the weighted group action covers every graph permutation. Fix a vertex that can reach every vertex. The scalar polynomial X^(m−1)−1 splits into distinct linear factors over the base field, and the group supplies each listed root by a scalar action over the identity permutation.")),
            Statement("Partition", "Complete group-indexed partitions",
                "A partition is an orthogonal family of idempotents indexed by the finite group, with sum 1.", DescribeRole.Definition),
            Statement("exists_partition", "Recovering the partition",
                "For each nonzero permutation factor, a fixed lift isolates a scalar root. The distinct roots give a further idempotent decomposition, which is reindexed by the lifted group elements. The zero permutation factors contribute zero."),
            Statement("partition_eq", "Uniqueness",
                "Faithfulness over the base field means distinct group elements differ on some input coordinate. That difference is a unit after transport, forcing the corresponding cross products of idempotents to vanish."),
            Statement("assemble", "Constructing an actual automorphism",
                "Apply the group actions with the idempotents as coefficients. On each factor the map is one group action, so it is invertible and preserves the actual product.", DescribeRole.Definition),
            Statement("assemble_matrix", "Matrix of the assembled action",
                "The resulting matrix is the sum of the transported group matrices weighted by the partition idempotents."),
            Statement("pointsEquiv", "All point rings",
                "The correspondence is a bijection over every commutative algebra of points, including zero and nonreduced rings.", DescribeRole.Definition),
            Statement("convolution", "Convolution of partitions",
                "For a group element k, sum p(g)q(h) over all pairs with gh = k.", DescribeRole.Definition),
            Statement("partitionGroup", "Group of idempotent points",
                "Multiplication is convolution. The identity is supported at the identity of H, and inversion reindexes by group inverse.", DescribeRole.Definition),
            Statement("assemble_mul", "Compatibility with composition",
                "The action of a convolution is the composite of the two assembled actions in the same order."),
            Statement("mapPartitionHom", "Base change of partitions",
                "Applying a ring homomorphism coefficientwise to a partition defines a group homomorphism.", DescribeRole.Definition),
            Statement("assemble_map", "Compatibility with base change",
                "Applying a ring homomorphism to the action is equivalent to mapping the partition, the group coefficients, and the inputs."))));
}
