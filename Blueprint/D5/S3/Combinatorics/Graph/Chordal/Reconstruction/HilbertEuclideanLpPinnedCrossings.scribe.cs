using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class HilbertEuclideanLpPinnedCrossingsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/HilbertEuclideanLpPinnedCrossings";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate-line copies of a pinned chordal template turn a balanced dual flow into a lower bound for finite chordal gain reconstruction.",
        H("Pinned chordal reconstruction and Jung crossings"),
        Blocks(
            Result("word-core", "pinned_word_core_reconstruction", "The finite copying bound",
                "Let a finite chordal template have a pinned clique of size s. Its skew gain has unit triangle-curl cap and unit pinned edge cap. A supported dual flow of positive mass M vanishes on pinned edges and has zero divergence at each fresh vertex. Write N for its pairing with the gain.",
                "For a positive word length L, form the complete word core and attach one copy of the template along each coordinate line. The copied gain takes the pinned gain at the first differing coordinate on each core edge. It has unit triangle-curl cap. The copied graph is chordal and every nonnegative edge residual cap is at least the ratio with numerator N minus M times the square root of (s minus 1) over L and denominator M plus the same correction.",
                "Average the flow pairing over coordinate lines. The pinned divergence at a word is a sum of its letter divergences. Subtract a pivot potential on the core and center the letter counts by their means. Scalar variance and Cauchy–Schwarz control the remaining pairing by the square-root correction times one plus the residual cap."),
            Result("uniform-word-core-cap", "pinned_ratio_le_uniform_word_core_cap", "The limiting lower bound",
                "Every nonnegative cap achievable on all finite copies is at least N over M. For every strictly smaller threshold the square-root correction falls below its positive margin at a finite word length."),
            Result("rooted-height", "pinned_word_core_cliqueTree", "The rooted clique tree",
                "If the template has a clique tree with the pinned clique as its root bag, replace the roots of its copies by the word core. Distances from the root to every copied bag equal the original distances. Each vertex belongs to a connected subtree of bags."),
            Result("finite-strict-transfer", "exists_pinned_word_core_crossing", "Strict finite witnesses",
                "Every nonnegative threshold strictly below N over M is exceeded by a uniform positive residual margin on a finite word-core copy."),
            Result("star-upper", "hilbert_star_of_cliques_gain_potential", "The Hilbert bound on stars of cliques",
                "Every finite star of cliques with skew Hilbert gains of unit triangle-curl cap admits a potential with edge residual cap two minus (two minus the square root of two) divided by (one plus the square root of one plus twice the square root of two minus the square root of two). This number is strictly below 1.621.",
                "Gauge the core through a pivot. In each nonempty separator choose the enclosing center of each incoming gain cloud. The clouds have diameter at most two and corresponding sites differ by at most one after transport by their fresh edge. The weighted squared-distance identity bounds fresh-edge residuals between the centers. Interpolate with the potential given by one common separator site so the fresh-edge and incoming-edge caps coincide. A clique with empty separator takes its own pivot."),
            Result("height-two", "height_two_simplex_scalar_minimax", "The height-two scalar optimization",
                "The scalar minimax for the height-two orthogonal-simplex coefficients is (three plus twice the square root of two) divided by twice the square root of (one plus twice the square root of two). It exceeds 1.48939. The extremal transverse coefficient equals the square root of two."),
            Result("height-two-limit", "height_two_simplex_limit_crossing", "Finite copies approaching the height-two value",
                "With the same large simplex size in both blocks, a balanced two-level flow forces a pinned bound at least the scalar value times the square root of one minus the reciprocal block size. Every nonnegative threshold below the scalar value is therefore exceeded on a finite word-core copy."),
            Result("hilbert-three-halves", "hilbert_pinned_crossing_three_halves", "A finite Hilbert crossing above three halves",
                "A height-three orthogonal-simplex template with block sizes 37, 47, and 72 gives a finite word-core graph with reconstruction error above three halves."),
            Result("hilbert-height-fourteen", "hilbert_pinned_crossing_153225", "The finite Hilbert crossing above 1.53225",
                "The height-fourteen orthogonal-simplex template has a rational coefficient certificate whose dual pairing exceeds 1.53225 times its mass. Copying retains the strict gap at a finite word length."),
            Result("euclidean-plane", "euclideanPlane_pinned_crossing", "The planar crossing above 1.16557",
                "A planar rational pinned template gives a finite reconstruction lower bound strictly above 1.16557, which exceeds two over the square root of three."),
            Result("euclidean-three", "euclideanThree_pinned_crossing", "The dimension-three crossing above 1.2408",
                "A three-dimensional template gives a finite reconstruction lower bound above 1.2408. Its last block uses a two-point simplex in one dimension, orthogonal to the two axial coordinates."),
            Result("euclidean-eleven", "euclideanEleven_pinned_crossing", "The dimension-eleven crossing above the Hilbert Jung threshold",
                "An eleven-dimensional template gives a finite reconstruction lower bound above 1.4145, which exceeds the square root of two. Its last block uses a simplex in seven dimensions, orthogonal to the four axial coordinates."),
            Result("all-euclidean-dimensions", "euclidean_all_dimensions_pinned_crossing", "The Euclidean Jung crossings",
                "In every Euclidean dimension d at least two there is a finite chordal unit-curl gain with reconstruction error strictly above the square root of 2d over (d plus one). For dimensions at least three, the first spoke cloud is a regular simplex and the second uses an axially displaced facet."),
            Result("signed-pair", "lp_signed_pair_pinned_crossing", "Signed-pair sites for the upper exponent range",
                "For every finite real p at least two, two disjoint finite signed-pair contact lists give a finite chordal obstruction above twice the real Lp Jung constant."),
            Result("all-real-exponents", "lp_all_exponents_pinned_crossing", "The real finite ell-p Jung crossings",
                "For every real p strictly between one and infinity, a finite ell-p target admits a finite chordal graph with unit triangle-curl gain and reconstruction error strictly above two to the power one over the smaller of p and its Hölder conjugate.",
                "Use overlapping Walsh contact lists for p at most two and disjoint signed-pair lists for p at least two. Choose the transfer first by the derivative of the extra spoke mass at zero, then a finite contact size, and finally a word length preserving the strict margin.",
                "Every finite exponent is covered by one of these two contact lists."),
            Result("unit-interval-exponents", "lp_unit_interval_pinned_crossing", "The real Lp Jung crossings on the unit interval",
                "For the corresponding real Lp witness, partition the unit interval into D equal cells. Embed a coordinate vector as the function with value D to the power one over p times its coordinate on each cell. The left inverse integrates on each cell and multiplies by D to the power one minus one over p. Hölder bounds its ell-p norm by the Lp norm. Applying it to any Lp potential transfers the finite residual lower bound through the isometric embedding."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}
