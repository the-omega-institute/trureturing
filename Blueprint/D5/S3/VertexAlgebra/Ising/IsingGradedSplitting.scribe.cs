using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Ising;

internal sealed class IsingGradedSplittingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal highest-weight extraction and algebraic cyclic coverage for a graded Ising action.",
        H("Graded Splitting for One Ising Axis"),
        Blocks(
            Paragraph(Text("Let L(n) be a family of complex linear endomorphisms indexed by the integers. "
                + "In the splitting and coverage theorems, the carrier is a complex inner-product space "
                + "with subspaces G(e) indexed by integer degrees. The shift law sends G(e) to G(e − n) "
                + "under L(n), and the adjoint law pairs L(n) with L(−n).")),
            Entry("ising-graded-highest-weight", "IsHighestWeight", "Highest-weight vector",
                "A vector x of weight h is nonzero, satisfies L(0)x = h·x, and is killed by every "
                + "positive mode.", DescribeRole.Definition),
            Entry("ising-graded-cubic", "HasIsingCubic", "Ising cubic condition",
                "Every highest weight h satisfies h(2h − 1)(16h − 1) = 0.", DescribeRole.Definition),
            Entry("ising-graded-invariant", "IsInvariant", "Invariant submodule",
                "A submodule is invariant if every integer mode preserves it.", DescribeRole.Definition),
            Entry("ising-graded-cyclic", "cyclic", "Cyclic submodule",
                "Take the intersection of all invariant submodules containing the given vector.",
                DescribeRole.Definition),
            Entry("ising-graded-orthogonal-split", "highestWeight_orthogonal_split",
                "Orthogonal splitting in one grade",
                "Assume G(d) is finite dimensional, the shift and adjoint laws hold, U is invariant "
                + "and contains G(e) for every e < d, and L satisfies the Ising cubic. In G(d), "
                + "let K = U ∩ G(d) and R = Kᗮ. Then K and R are complementary, every positive mode "
                + "kills R, and R has an orthonormal basis of highest-weight vectors with weights "
                + "0, 1/2, or 1/16. Every vector of G(d) is a sum of a vector of K and a linear "
                + "combination of that basis."),
            Entry("ising-graded-highest-weight-index", "GradedHighestWeights",
                "Homogeneous highest-weight generators",
                "Use vectors in a nonnegative integer grade that have highest weight 0, 1/2, or 1/16.",
                DescribeRole.Definition),
            Entry("ising-graded-finite-sum", "exists_finite_sum_cyclic", "Cyclic coverage",
                "Assume every nonnegative grade is finite dimensional, negative grades vanish, "
                + "the nonnegative grades algebraically span the carrier, the shift and adjoint laws hold, "
                + "and L satisfies the Ising cubic. Each vector is a finitely supported sum indexed by "
                + "the homogeneous highest-weight generators, with each summand in its generator’s "
                + "cyclic submodule."),
            Describe.Lean(DescribeId.Create("ising-graded-negative-cubic"),
                DeclarationHandle.Create(Prefix + "hasIsingCubic_negative"), H("Cubic for the actual odd modes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume lattice data with unit Gram determinant, positive definite "
                    + "real Gram matrix, rank 24, and no norm-two charges. For B(a,a) = 4 and s² = 1, "
                    + "the actual odd axis modes satisfy the Ising cubic. Applying L(1) to the "
                    + "first-descendant constraint gives the cubic on each nonzero highest-weight vector. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_null_constraint"),
                    Text("."))), DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
