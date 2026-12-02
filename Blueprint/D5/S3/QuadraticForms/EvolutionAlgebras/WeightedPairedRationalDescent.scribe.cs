using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedRationalDescentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.";
    private const string Digest = "Unique root-normalized descent of weighted paired graph lifts.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Rational descent of weighted paired graph lifts"),
        Blocks(
            Statement("normalized_lift_descends", "Descent with the root phase fixed",
                "Fix a vertex that reaches all vertices along weak paths and give every edge a nonzero weight. Over a nonzero commutative algebra of a field, any weighted lift has a unique base-field lift with the same permutation and phase one at that vertex. Dividing the phases by their root value gives the base change of this lift. A forward edge multiplies the normalized phase by the ratio of the permuted weight to the original weight. Traversing the edge backwards multiplies by the inverse ratio."),
            Statement("normalized_corner", "Rational lifts on permutation factors",
                "For arity at least two, let the weights be supported exactly on the edges of a finite loopless graph and choose a root from which every vertex is reachable along weak paths. Then each nonzero permutation corner of an actual automorphism has a unique normalized base-field lift and a unique scalar root of unity. The projected automorphism is the base-changed lift multiplied by that scalar. Its value at the image of the root coordinate on the all-ones vector gives the scalar in the corner ring, including when the ring has nilpotents."),
            Statement("assembleNormalizedPartition", "Assembly from a scalar-twisted partition",
                "For arity at least two, fix a root and a complete orthogonal idempotent partition indexed by row permutations. On every nonzero piece choose a base-field lift with phase one at the root and induced row permutation equal to the index of that piece, together with a root of unity in its corner ring whose order divides the arity minus one. The separate actions assemble to a unique automorphism whose canonical permutation partition is the given one. Under the looplessness, weight-support, and weak reachability hypotheses above, rational descent on each corner gives the converse. This classifies the ring-valued points without a splitting or separability hypothesis on the scalar polynomial.",
                DescribeRole.Definition))));
}
