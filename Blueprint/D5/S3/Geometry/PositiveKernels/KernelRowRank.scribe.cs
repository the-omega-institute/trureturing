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
        H("Full kernel rows from a finite sample"),
        Blocks(
            Paragraph(Text("Let K be a kernel over a field F and p a finite tuple. Its sampled "
                + "matrix G records K on pairs of sample points. The sampled rows are functions "
                + "on the whole domain. Let L send coefficients a to the full-row combination "
                + "Σᵢ aᵢ K(p(i), ·). Empty tuples and repeated points are allowed.")),
            Result("thm-kernel-row-outside-columns", "outside_columns_mem_range_iff",
                "The exact condition on outside columns",
                "Every left null vector of G gives a relation among the full sampled rows "
                + "exactly when each column (K(p(i), x)) for x outside the tuple belongs to the "
                + "column space of G. Sampled columns are already in that space. Every global "
                + "row relation restricts to the sample. For an outside column in the range, "
                + "associativity of matrix multiplication makes its pairing with every left "
                + "null vector zero. Conversely, every linear functional on the coefficient "
                + "space has the form of a dot product with a vector, obtained by evaluating "
                + "the functional on the coordinate basis. If it annihilates the column space, "
                + "that vector is left null. Thus each outside column annihilated by all left "
                + "null vectors belongs to the double annihilator, which equals the column "
                + "space. Over the reals, sample false from the Bool kernel with both rows "
                + "(0, 1), ordered false then true. The outside column is 1 and escapes the "
                + "zero column space. The coefficient 1 gives a sampled left relation that "
                + "fails at true."),
            Result("thm-kernel-row-rank-condition", "outside_columns_mem_range_iff_rank_map_eq_finrank_span",
                "The exact condition for the rank identity",
                "For any field embedding e from F into E, the rank of the entrywise image "
                + "of G over E equals the F-dimension of the full-row span exactly when "
                + "each outside column belongs to the column space of G over F. Restriction "
                + "includes the kernel of L in the kernel of the sampled transpose. "
                + "Rank-nullity and invariance under transpose turn equality of ranks into "
                + "equality of those kernels. The frozen QuantumMaxFlowBound.rank_map_algebraMap "
                + "identifies the rank after embedding with the original rank. Under the "
                + "outside-column condition, independence of n rows is equivalent to rank n."),
            Describe.Lean(DescribeId.Create("thm-psd-block-completion"),
                DeclarationHandle.Create(Owner + "exists_posSemidef_completion_iff"),
                H("Completing one prescribed column"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Divergence/mathlib2026schurcomplement")),
                Blocks(Paragraph(Text("Over a partially ordered field with a star-ordered ring "
                    + "structure, take a finite square matrix G and a column b. A Hermitian "
                    + "PSD matrix A with sampled rows [b | G] exists exactly when G is PSD "
                    + "and b lies in its column space. Restriction gives the PSD condition. "
                    + "For a row a annihilating G, put w = (0, a). Then wA = (ab, 0), so "
                    + "the quadratic form w A w* on the conjugate-transpose column w* is zero. "
                    + "Positivity gives A w* = 0, hence wA = 0 by Hermitian symmetry. "
                    + "Thus every left annihilator kills b, and the finite-dimensional double "
                    + "annihilator criterion puts b in the column space. Conversely, choose "
                    + "v with Gv = b and take the congruence [v | I]* G [v | I]. Its "
                    + "new diagonal is determined by this choice of v."))),
                DescribeRole.Theorem),
            Result("thm-kernel-row-relations", "vecMul_eq_zero_iff", "One-point PSD certificates",
                "Embed F in a partially ordered field E with star satisfying the star-ordered "
                + "ring axioms. If the rank of G over F is deficient, require a PSD matrix "
                + "for each outside point x, indexed by the tuple obtained by prepending x "
                + "to p. Only its sampled rows are prescribed, including their embedded "
                + "entries at x. Under this premise, for each coefficient vector a, the left "
                + "product aG vanishes exactly when L(a) is zero. A one-column completion "
                + "gives a range solution over E, and an F-linear retraction of the embedding "
                + "descends it to F. At full rank every column belongs to the range. The "
                + "completion premise is also vacuous when there are no outside points. For "
                + "the Bool kernel equal to −1 at (true, true) and zero elsewhere, sample "
                + "false. The zero matrix is a completion, although the actual extension "
                + "has a negative diagonal. For the Bool kernel equal to −1 at (false, false) "
                + "and zero elsewhere, sample false twice. The outside column is zero, but "
                + "the prescribed negative diagonal precludes a PSD completion."),
            Result("thm-kernel-row-right-nullspace", "mulVec_zero_iff_row_relation_iff_ker_eq",
                "When right null vectors detect the same relations",
                "Over any field F, the right-null law Ga = 0 if and only if L(a) = 0 "
                + "holds for every coefficient vector a exactly when every outside column "
                + "belongs to the column space of G and G and its transpose have the same "
                + "kernel. If the right-null law holds, the kernel of L equals the right "
                + "kernel and lies in the left kernel by restriction. The two sampled kernels "
                + "have equal dimension by rank-nullity and invariance under transpose. The "
                + "inclusion is therefore equality, and the left-null criterion gives the "
                + "column condition. Conversely, the column condition identifies the kernel "
                + "of L with the left kernel, and kernel equality gives the right-null law. "
                + "Under the column condition, the earlier conditional corollary follows, "
                + "with the right-null law equivalent to equality of the sampled kernels "
                + "alone. The one-point PSD premise certifies the column condition. Sample "
                + "symmetry gives kernel equality. For the real matrix [[0, 1], [1, 0]], "
                + "sampling only the first point gives equal sampled kernels but an escaping "
                + "outside column. For a kernel on two points with both points sampled, "
                + "the nonsymmetric complex PSD matrix [[2, i], [−i, 2]] has zero kernels "
                + "since its determinant is 3. The singular PSD matrix [[1, i], [−i, 1]] "
                + "is the outer product of (1, −i) with its conjugate transpose. Its right "
                + "product with (−i, 1) is zero, but the left product is (−2i, 2)."),
            Result("thm-kernel-row-rank", "rank_eq_finrank_span", "Rank over the coefficient field",
                "Given a field embedding e into a partially ordered field E with star "
                + "satisfying the star-ordered ring axioms, assume the one-point PSD "
                + "completion premise for outside points when the rank of G over F is "
                + "deficient. Then the rank of G over F equals the F-dimension of the "
                + "full-row span. The transpose and L have the same kernel by the left-null "
                + "theorem. Rank-nullity and invariance under transpose give the equality. "
                + "For the real matrix [[0, 1], [1, 0]], sample only the first point. The "
                + "sampled matrix is PSD and has rank zero, whereas the row (0, 1) spans "
                + "a one-dimensional space. No PSD completion exists because a zero sampled "
                + "diagonal in a PSD matrix forces its sampled row to vanish."),
            Result("thm-kernel-row-rank-map", "rank_map_eq_finrank_span", "Rank after embedding",
                "Given e and the one-point PSD completion premise stated for the rank over F, "
                + "the rank of the entrywise image of G over E equals the F-dimension of "
                + "the full-row span. The premise supplies the outside-column condition, "
                + "and the exact mapped-rank criterion applies."),
            Result("thm-kernel-row-independence-map", "linearIndependent_iff_rank_map_eq",
                "Independence from the embedded Gram rank",
                "Given e and the one-point PSD completion premise for the embedding into E, "
                + "the n sampled full rows are independent over F exactly when the rank of "
                + "the embedded G over E is n. The mapped-rank identity supplies the span "
                + "dimension for the finite-family cardinality test. For rational rows "
                + "with these certificates over the reals, a real Gram rank bound bounds "
                + "the size of every independent sampled family."),
            Result("thm-kernel-row-independence", "linearIndependent_iff_rank_eq",
                "Independence from the original Gram rank",
                "Given e and the one-point PSD completion premise, the n sampled full "
                + "rows are independent over F exactly when G has rank n over F. The "
                + "outside-column condition alone also suffices for both independence "
                + "equivalences by the exact rank identity. Either independence equivalence "
                + "can also hold with both sides false when the column condition fails. "
                + "For the real Bool kernel with both rows (0, 1), sample false twice. "
                + "The full rows are dependent and the sampled matrix has rank zero, "
                + "while its outside column (1, 1) escapes the zero column space.")),
        []));
}
