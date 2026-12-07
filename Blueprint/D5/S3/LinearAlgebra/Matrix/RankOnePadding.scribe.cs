using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RankOnePaddingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/RankOnePadding.";
    private static readonly LibraryNoteRef Liu =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A scalar resolvent test for rank-one padding and a small-parameter stability theorem.",
        H("Rank-One Padding and Positive Stability"),
        Blocks(
            Paragraph(Text("Throughout, matrix index types are finite and have decidable equality. "
                + "For a core indexed by ι, 𝟙 denotes the all-ones column and wᵀ the row formed from the real weights "
                + "cast to ℂ. The transpose and dot product use no complex conjugation.")),
            Definition("rank-one-padding-metric", "paddingMetric", "The padding metric",
                "For w from ι to ℝ and real K, paddingMetric(w, K) = I + K⁻¹ · 𝟙wᵀ over ℂ."),
            Definition("rank-one-padding-compression", "paddedCompression", "The padded compression",
                "For a complex square matrix T on ι, w from ι to ℝ and real k, K, put M = paddingMetric(w, K). "
                + "Then paddedCompression(T, w, k, K) = I + k · (M⁻¹T)."),
            Definition("rank-one-padding-resolvent-scalar", "resolventScalar", "The resolvent numerator",
                "For a complex square matrix T on ι, w from ι to ℝ and t in ℂ, "
                + "resolventScalar(T, w, t) = t · wᵀ(tI − T)⁻¹𝟙. The definitions use Lean's matrix inverse."),
            Theorem("rank-one-padding-metric-determinant", "paddingMetric_det", "Determinant of the padding metric",
                "For w from ι to ℝ and real K, det(paddingMetric(w, K)) is the real expression "
                + "1 + K⁻¹ · ∑ᵢ w(i) cast to ℂ.",
                "Mathlib's `Matrix.det_one_add_replicateCol_mul_replicateRow` reduces the determinant to one scalar "
                + "entry. The dot product of w with 𝟙 is the sum of the weights."),
            Theorem("rank-one-padding-pencil-factor", "paddedCompression_pencil_factor",
                "The shifted compression after multiplication by the padding metric",
                "Let T be a complex square matrix on ι, w from ι to ℝ, k and K real, and z and t complex. "
                + "Put M = paddingMetric(w, K) and A = paddedCompression(T, w, k, K). If z − 1 = kt "
                + "and det M is a unit, then M(zI − A) = k · ((tI − T) + (t/K) · 𝟙wᵀ).",
                "Expand A and cancel MM⁻¹ using the unit determinant. The relation z − 1 = kt absorbs the identity "
                + "term and expansion of tM gives the rank-one correction."),
            Theorem("rank-one-padding-pencil-determinant", "paddedCompression_pencil_det",
                "Determinant of the shifted compression",
                "Let T be a complex square matrix on ι, w from ι to ℝ, k and K real, and z and t complex. "
                + "Put M = paddingMetric(w, K) and A = paddedCompression(T, w, k, K). If z − 1 = kt "
                + "and det M and det(tI − T) are units, then det M · det(zI − A) equals "
                + "k raised to Fintype.card ι times det(tI − T) times (1 + resolventScalar(T, w, t)/K).",
                "Take determinants in `paddedCompression_pencil_factor` and use Mathlib's `Matrix.det_smul`. "
                + "Apply `Matrix.det_add_replicateCol_mul_replicateRow` to tI − T with update vectors (t/K)𝟙 "
                + "and w. The remaining unit-indexed determinant is the scalar factor in the statement."),
            Theorem("rank-one-padding-pointwise-resolvent-test", "paddedCompression_det_ne_zero_of_lt",
                "A pointwise resolvent test for the padded compression",
                "Let T be a complex square matrix on ι, w from ι to ℝ, and k and K real with k > 0 and ∑ᵢ w(i) ≥ 0. "
                + "Suppose det(tI − T) ≠ 0 and ‖resolventScalar(T, w, t)‖ < K for every complex t "
                + "with Re(t) ≤ −1/k. Then det(zI − paddedCompression(T, w, k, K)) ≠ 0 for every complex z "
                + "with Re(z) ≤ 0.",
                "Set t = (z − 1)/k. The resolvent inequality gives K > 0. The metric determinant is positive as a "
                + "real scalar, and the scalar correction has the form 1 + u with ‖u‖ < 1. "
                + "All factors on the right of `paddedCompression_pencil_det` are nonzero."),
            Theorem("rank-one-padding-uniform-resolvent-test", "paddedCompression_det_ne_zero",
                "A uniform resolvent test for the padded compression",
                "Let T be a complex square matrix on ι, w from ι to ℝ, and k, K, B real with k > 0, ∑ᵢ w(i) ≥ 0, "
                + "and B < K. Suppose det(tI − T) ≠ 0 and ‖resolventScalar(T, w, t)‖ ≤ B for every complex t "
                + "with Re(t) ≤ −1/k. Then det(zI − paddedCompression(T, w, k, K)) ≠ 0 for every complex z "
                + "with Re(z) ≤ 0.",
                "Compose the bound by B with B < K and apply `paddedCompression_det_ne_zero_of_lt`."),
            Definition("rank-one-padding-positive-stability", "PositiveStable", "Positive stability",
                "For a complex square matrix A on ι, PositiveStable(A) means det(zI − A) ≠ 0 "
                + "for every complex z with Re(z) ≤ 0."),
            Theorem("rank-one-padding-spectrum-characterization", "positiveStable_iff_spectrum",
                "Positive stability and the spectrum",
                "For a complex square matrix A on ι, PositiveStable(A) holds if and only if its spectrum over ℂ "
                + "is contained in the open right half-plane {z in ℂ | 0 < Re(z)}.",
                "Mathlib's `spectrum.mem_iff` and `Matrix.isUnit_iff_isUnit_det` identify spectral membership "
                + "with vanishing of det(zI − A)."),
            Theorem("rank-one-padding-small-parameter-blocks", "positiveStable_fromBlocks_small_parameter",
                "Stability of a block matrix for small positive parameters",
                "Let a, B, C, D be functions of a real parameter, continuous at 0, taking values in ℂ and in complex "
                + "matrices of shapes Unit × ι, ι × Unit, and ι × ι, respectively. Assume Re(a(0)) > 0 and "
                + "PositiveStable(D(0)). There exists a real δ > 0 such that for every real 0 < ε < δ, the "
                + "block matrix on Unit ⊕ ι with blocks a(ε)I, εB(ε), εC(ε), εD(ε) in row order is positive stable.",
                "For Re(z) ≤ 0, the pivot z − a(ε) stays uniformly away from zero near ε = 0. By Mathlib's "
                + "`Matrix.det_fromBlocks₁₁`, the Schur complement, divided by ε, is "
                + "(z/ε)I − (D(ε) + ε(z − a(ε))⁻¹ C(ε)B(ε)). Mathlib's `upperHemicontinuous_spectrum` gives an open "
                + "neighborhood of stable matrices about D(0). Compactness of the closed disk containing all inverse "
                + "pivots gives a common parameter interval. Since Re(z/ε) ≤ 0, the shifted determinant is nonzero."),
            Theorem("rank-one-padding-small-parameter-rank-one", "positiveStable_rankOne_small_parameter",
                "Stability near a rank-one matrix",
                "Let n and ι be finite index types with decidable equality and J = Unit ⊕ ι. Let R be a complex square "
                + "matrix on n, B a real-parameter family of such matrices and c a real-parameter complex function. "
                + "Let a be complex and let P and Q be complex matrices of shapes J × n and n × J with PQ = I and "
                + "QP = I. Assume PRQ has blocks aI, 0, 0, 0 in row order, B and c are continuous at 0, "
                + "Re(c(0)a) > 0, and the lower-right block of PB(0)Q is positive stable. Then some real δ > 0 "
                + "satisfies PositiveStable(c(ε)R + εB(ε)) for every real 0 < ε < δ.",
                "Conjugation puts the perturbation into `positiveStable_fromBlocks_small_parameter` with pivot "
                + "c(ε)a plus ε times the upper-left entry of PB(ε)Q. The other three blocks are ε times those of "
                + "PB(ε)Q. Mathlib's `Matrix.det_conj_of_mul_eq_one` transfers shifted determinant nonvanishing "
                + "back to the original coordinates. Liu uses this rank-one decomposition for the zero-column clone "
                + "in [Lemma 2.3 of arXiv:2612.00072v2](https://arxiv.org/html/2612.00072v2#S2.Thmtheorem3).",
                AssessedProvenance.FromRepo(Liu)))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
