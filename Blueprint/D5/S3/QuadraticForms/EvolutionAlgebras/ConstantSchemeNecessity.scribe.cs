using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class ConstantSchemeNecessityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.";
    private const string Digest = "Constant points force split separable scalars and a central cyclic subgroup.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Necessary conditions for constant automorphism points"),
        Blocks(
            Paragraph(Text("Write n = m − 1 > 0 and choose a finite basis of a nonzero algebra over a field K. The product is m-linear. A nonempty basis supplies a diagonal entry from which to recover a scalar.")),
            Statement("scalarAut", "Scalar automorphisms",
                "An nth root of unity acts by multiplication. Multilinearity scales the product by the mth power, which equals the scalar itself.", DescribeRole.Definition),
            Statement("scalarAut_closedCentral", "The central scalar subgroup",
                "Linear maps commute with scalar multiplication. The image is defined on every point ring by vanishing off-diagonal entries, equality of the diagonal entries, and the nth-power relation on one diagonal entry."),
            Statement("extendProduct", "Coefficient extension",
                "Extend the structure constants of the product in the coordinate basis to the given commutative algebra of points.", DescribeRole.Definition),
            Statement("HasConstantPoints", "The constant point hypothesis",
                "Fix an action of the finite group over K. Over every commutative K-algebra in the universe of K, an equivalence describes the automorphisms of the extended product by complete orthogonal idempotent partitions. Each matrix entry is the partition-weighted sum of the corresponding extended action coefficients.", DescribeRole.Definition),
            Statement("constant_points_necessary", "Splitting and the central cyclic subgroup",
                "Apply the point description to the universal scalar over K[X]/(X^n−1). One diagonal entry puts the generator in the image of the algebra map from K-valued functions on the group, so that map is surjective. The product of the linear factors for the distinct values of a preimage annihilates the generator, forcing X^n−1 to split and be separable. Its n distinct roots give a primitive root. Over K every complete orthogonal partition selects a single group element. Faithfulness then identifies the scalar roots of unity with a central cyclic subgroup of order n."))));
}
