using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class AllDimKLLChordalGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The König–Lewis–Lin bound holds for every finite chordal graph with gains in a real normed space of dimension at least two. The planar bound is sharp. In every higher dimension one positive margin works for all norms and all finite chordal graphs.",
        H("König–Lewis–Lin bounds for chordal reconstruction"),
        Blocks(
            Result("spherical-transfer", "reconstruction_le_of_spherical_bound",
                "From spherical moments to a chordal fit",
                "Minimize the supremum norm of the edge residual over the image of the gradient map. A norming functional on the quotient gives an annihilating collection of edge functionals with total dual norm at most one.",
                "Apply scalar chordal reconstruction to each normalized edge functional. The weighted map to the finite Euclidean edge space has a range of dimension at most the ambient dimension. An orthonormal basis of this range gives a Parseval identity for the rows. Its kernel is the kernel of the normalized observations on all coordinates with positive weight.",
                "Conservation cancels the contribution of scalar potentials in the trace. The resulting double sum is bounded by the weighted absolute inner products of the normalized rows. Cauchy–Schwarz bounds the squared total weight by the ambient dimension. The Parseval identity and the arithmetic–geometric mean inequality bound the quadratic moment by one."),
            Result("kll-bound", "kll_chordal_reconstruction_le", "Universal upper bound",
                "Every finite chordal graph with unit triangle curls has a fit with residual at most (2 + (d − 1) √(d + 2)) / (d + 1) in a real normed space of dimension d ≥ 2.",
                "Subtract the trace terms from the fourth tensor power of a unit vector. Pairing the resulting traceless symmetric tensors gives the monic degree-four zonal harmonic. Its weighted pair average is a squared norm.",
                "At s = 1 / √(d + 2), the difference between the quartic majorant and the absolute correlation has the factorization c(1 − t)(t − s)²(t + 1 + 2s) for t between zero and one. The harmonic and the two moment caps give the stated coefficient."),
            Result("planar-upper", "kll_chordal_dim_two_le", "The planar upper bound",
                "At dimension two, the König–Lewis–Lin expression is 4/3. The hexagonal witnesses approach 4/3 from below on finite chordal path powers."),
            Result("arithmetic-gap", "kll_chordal_gap_nonsquare_or_even_square",
                "Nonsquare and even-square gaps",
                "Use a graph on the spherical directions whose edges record absolute correlations in a band about s. The signed matrix of a clique has zero diagonal and entries ±1 elsewhere. A Gram matrix of rank at most d approximates its scalar shift.",
                "Squared overlaps of orthonormal bases give a fractional selection of small shifted eigenvalues from the nullspace of the Gram matrix. A subset of the same cardinality has no larger squared cost.",
                "For nonsquare d + 2, the conjugate eigenvalues ±√(d + 2) have equal multiplicity. The nonzero eigenvalues of the integer matrix obtained by squaring and shifting have an absolute product of at least one. For an even square, reduction modulo two bounds the multiplicity of the negative square root by one, and the shifted integer matrix gives the corresponding product bound.",
                "At the specified widths, the near factors and the row-sum bounds would force the nonzero product below one. Excluding the clique bounds its total pair weight by Motzkin–Straus. The quartic slack outside the band then yields the positive margin seidelGap."),
            Result("dimension-seven-gap", "kll_chordal_gap_dim_seven",
                "The gap in dimension seven",
                "The dimension-seven fit has residual at most 5/2 − 1/4800².",
                "A trace within 1/4800² of the bound selects 28 anchors with correlations near one third in absolute value. The signed integer Gram matrix has an even quadratic defect. The squared correlation error bounds each defect strictly below the spacing between even integers, forcing the rounded matrix to be a tight-frame Gram matrix.",
                "The localized fourth moment bounds the mass of every near-parallel cluster. Pair energy controls the centroid Gram matrix and the variance within each cluster. Projection onto the exact frame's row space gives an invertible linear alignment and bounds the sum of the squared alignment errors by one eighth of the squared Gram error.",
                "In the exact frame norm, weighted scalar cycle decomposition bounds the reconstruction residual by (5/2)(1 − 1/300). The transfer uses the common spherical budget for the radial and angular losses to preserve the stated margin."),
            Result("dimension-three-gap", "kll_chordal_gap_dim_three",
                "The gap in dimension three",
                "The rational margin 10⁻⁷⁵ below the golden ratio holds uniformly for finite chordal graphs and three-dimensional real norms.",
                "Two anchored correlations determine the six possible lines in the exact icosahedral frame. Bounds on the two anchor evaluations and the normal coordinate give a quantitative covering radius. The localized fourth moment supplies positive mass on every line.",
                "The scalar residuals along a frame constrain how often the label can change around chordal cycles. The frame estimate and directional approximation give the uniform margin."),
            Result("uniform-rate", "kll_chordal_gap_omega_d_neg_seven_halves",
                "A uniform lower bound for the gap",
                "The gap is bounded below by 10⁻⁷⁵ times (d + 2) to the power −7/2 for every d ≥ 3.",
                "Use the arithmetic widths when d + 2 is nonsquare or an even square. For odd q ≥ 5, the dimension d = q² − 2 is at least twenty-three, so the dimension-independent reconstruction bound of four first gives a gap of at least one tenth. This implies the odd-square margin 1/(2⁴²q⁷). Combining these cases with the two exceptional margins gives the uniform coefficient."),
            Result("strict-all-dimensions", "kll_chordal_strict_gap_all_dim_ge_three",
                "Strict improvement in every dimension above two",
                "For each integer d ≥ 3, the uniform rate gives a positive margin depending only on d."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}
