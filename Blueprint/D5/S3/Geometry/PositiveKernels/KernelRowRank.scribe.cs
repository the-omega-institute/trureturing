using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.PositiveKernels;

internal sealed class KernelRowRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/PositiveKernels/KernelRowRank.";

    private static DocumentBlock Result(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much of a kernel row does a finite Gram sample determine?",
        H("Full kernel rows from one-point Gram extensions"),
        Blocks(
            Paragraph(Text("Sample n points of a kernel K with coefficients in a field F. Its Gram "
                + "matrix records the values on pairs from that sample. Each selected row is also "
                + "a function on the whole point set. Embed F into a star-ordered field E. Assume "
                + "that if the sample is rank deficient, adjoining any point outside it gives "
                + "a positive semidefinite Gram matrix over E. Empty samples and repeated sample "
                + "points are allowed.")),
            Result("thm-kernel-row-relations", "vecMul_eq_zero_iff", "Left null vectors",
                "A coefficient vector lies in the sampled Gram matrix's left null space exactly "
                + "when its combination of complete rows vanishes. Evaluating a global relation "
                + "at the sampled points gives one direction. For the converse, the left-null "
                + "equation already covers those points. At full rank it forces every coefficient "
                + "to be zero. For any remaining point, embed the coefficients into E and give "
                + "the added point coefficient zero. The left product on the extension vanishes "
                + "in all sampled coordinates. Hermitian symmetry identifies its star with the "
                + "right product of the starred vector. The quadratic form vanishes because the "
                + "only untested coordinate has coefficient zero. The PSD zero-form criterion "
                + "then kills the whole product. Injectivity of the embedding gives the row "
                + "relation at the added point over F."),
            Result("thm-kernel-row-right-nullspace", "mulVec_zero_iff_row_relation_iff_ker_eq",
                "When right null vectors detect the same relations",
                "The right-null law holds for every coefficient vector exactly when the Gram "
                + "matrix and its transpose have equal kernels. The transpose detects the "
                + "left-null relations, so the criterion follows by comparing membership for "
                + "each vector. Sample symmetry suffices. Both kernels also vanish for the "
                + "nonsymmetric complex PSD matrix [[2, i], [−i, 2]], whose determinant is 3. "
                + "The matrix is the identity plus the outer product of (1, −i) with its "
                + "conjugate. The outer product alone gives the singular PSD matrix "
                + "[[1, i], [−i, 1]]. Its right product with (−i, 1) is zero, while the same "
                + "combination of its rows is (−2i, 2). Taking both points as the sample, all "
                + "one-point extensions of either matrix are PSD by pullback."),
            Result("thm-kernel-row-rank", "rank_eq_finrank_span", "Rank over the coefficient field",
                "The Gram rank over F equals the F-dimension of the span of the complete "
                + "sampled rows. The transpose and the global row combination map have the "
                + "same kernel by the left-null result and hence the same rank by rank-nullity. "
                + "Transpose preserves rank. Positivity on the original sample alone does not "
                + "suffice. For the symmetric real matrix [[0, 1], [1, 0]], sample only the first "
                + "point. The sampled matrix is zero and the full sampled row is (0, 1), so "
                + "the two ranks are zero and one. The extension by the second point has "
                + "quadratic form −2 on (1, −1)."),
            Result("thm-kernel-row-rank-map", "rank_map_eq_finrank_span", "Rank after embedding",
                "Taking the rank over E after embedding the entries gives the same F-dimension. "
                + "Scalar extension preserves the finite dimension of the column space."),
            Result("thm-kernel-row-independence-map", "linearIndependent_iff_rank_map_eq",
                "Independence from the embedded Gram rank",
                "The n selected rows are linearly independent over F exactly when the rank of "
                + "the Gram matrix over E is n. In particular a real Gram rank budget bounds "
                + "the number of independent rational rows."),
            Result("thm-kernel-row-independence", "linearIndependent_iff_rank_eq",
                "Independence from the original Gram rank",
                "The same independence criterion is obtained by taking the Gram rank over F.")),
        []));
}
