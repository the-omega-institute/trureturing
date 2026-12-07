using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.Golay;

internal sealed class LeechCubicProbeRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sixty-six regular probes for the actual cubic Golay Leech rotation",
        H("Sixty-six regular probes for the actual cubic Golay Leech rotation"),
        Blocks(
            Node("claim-1", "axisCoordinates", "The four-axis chart",
                "Work in the rational quadratic algebra with generator s satisfying s squared equals minus three. Put A=(3+s)/4 and B=(1-s)/4. The four axes of each original ordered tetrad have coordinates (A,B), (-B,B), (-B,A), and (-B,-B) in the projected difference frame. The order is the literal Golay order, including (6,5,13,8) and the final tetrad (9,12,21,23).", DescribeRole.Definition),
            Node("claim-2", "blockProjection", "The spectral projection",
                "For the actual signed Hadamard block H, the projection is (3I-s(H+I))/6. The cubic block is H/2 and its defect is I-H/2. The difference frame consists of the projected defects of e0-e1 and e2-e3.", DescribeRole.Definition),
            Node("claim-3", "four_axis_chart", "The chart represents the projected defect",
                "Multiplying the difference frame by the transpose of the four-axis coordinate table gives the projection times the actual defect matrix. This identity checks all four axes, so the coordinates refer to the actual projected defects rather than an independently chosen coefficient matrix.", DescribeRole.Theorem),
            Node("claim-4", "block_spectral", "Spectral identities",
                "The displayed projection is idempotent. Applying the actual cubic block to it multiplies it by (-1+s)/2. All identities hold in characteristic zero before any complex realization.", DescribeRole.Theorem),
            Node("claim-5", "alphaPreimage", "The twelve actual polarizations",
                "Polarization 2b is the integer vector 4(e(b,0)-e(b,1)); polarization 2b+1 is 4(e(b,2)-e(b,3)), with e(b,j) the original axis at tetrad(b,j). Their actual real images alpha are formed by applying x minus cubic(x).", DescribeRole.Definition),
            Node("claim-6", "gammaAxes", "The regular support family",
                "For t from zero through nine let b=floor(t/2). List e(b,2) when t is even, followed by e(c,0),e(c,1) for b<c<5. For every listed axis j use 4(e(5,0)+j), then append the two anchors 4(e(5,0)+e(5,1)) and 4(e(5,2)+e(5,3)). For t=10 use 4(e(5,2)+e(0,0)). There are 11-t rows at t, hence sixty-six rows. Gamma is the actual cubic defect of this integer preimage.", DescribeRole.Definition),
            Node("claim-7", "actual_probes", "Actual lattice, length, and orthogonality",
                "Every alpha and gamma in a regular pair belongs to the original RealLeech lattice, has squared norm twelve for the original dot-over-eight pairing, and pairs to zero with its partner. The preimages have disjoint supports and use exactly the signed short vectors of LeechCubicRotation.short_probe. The proof reuses short_probe and defect_orthogonal, hence the original Golay congruences and the factor-three pairing identity.", DescribeRole.Theorem),
            Node("claim-8", "preimageCoordinates", "Coordinates in the size-four difference normalization",
                "For an integer preimage x, sum the four-axis coordinates times x/4 on each original ordered tetrad. Thus the twelve polarization preimages have unit coordinate vectors. The factor four agrees with the actual polarization normalization.", DescribeRole.Definition),
            Node("claim-9", "gamma_coordinates", "Coordinates from the actual supports",
                "Applying the coordinate map to each gamma preimage gives exactly the sum of the coordinate columns of its two actual support axes. The regular coefficient data are therefore derived from the original integer vectors.", DescribeRole.Theorem),
            Node("claim-10", "coefficientMatrix_actual", "Alternating coefficients of actual preimages",
                "Column (i,r) represents the increasing pair (i,i+1+r). Each matrix entry is the determinant of the two corresponding coordinates of alpha and gamma. The matrix vanishes in column groups strictly greater than its row group, so its group order is lower triangular.", DescribeRole.Theorem),
            Node("claim-11", "complexLift", "Exact characteristic-zero lift",
                "Send s to sqrt(3) times the complex imaginary unit through QuadraticAlgebra.lift. Its square is minus three. The eleven diagonal blocks have sizes eleven through one. Explicit rational quadratic inverse certificates are checked by multiplication, then mapped to the complex numbers. No field map to a finite field and no factorial determinant expansion is used.", DescribeRole.Definition),
            Node("claim-12", "complex_det_ne_zero", "Nonzero complex determinant",
                "Each lifted diagonal block has a right inverse, so its determinant is nonzero. Matrix.BlockTriangular.det_fintype multiplies their determinants; its upper-triangular convention is applied with the reversed group order. This proves the determinant of the actual regular coefficient matrix is nonzero over the complex numbers.", DescribeRole.Theorem),
            Node("claim-13", "complex_rank", "Complex rank sixty-six",
                "The complex coefficient matrix has rank sixty-six. This is a characteristic-zero result for the explicitly defined regular support family. It is independent of any modular rank computation.", DescribeRole.Theorem),
            Node("claim-14", "actual_defect_coordinates", "Connection to the existing real cubic operator",
                "The complex lift of the literal defect block acting on any real vector equals the complexification of x-cubic(x), at each original ordered tetrad coordinate. The cubic operator is the existing LeechCubicRotation.cubic.", DescribeRole.Theorem),
            Node("claim-15", "projected_preimage_coordinates", "Expansion in the actual projected difference frame",
                "For every integer preimage and every ordered tetrad, its normalized projected defect is the difference frame multiplied by its claimed coordinates. The four-axis identity supplies the expansion for arbitrary integer coordinates, not only the sixty-six selected supports.", DescribeRole.Theorem),
            Node("claim-16", "complex_frame_injective", "Nondegenerate complex coordinate frame",
                "An explicit two by four left inverse of the local difference frame remains a left inverse after the complex lift. Consequently its two projected defect differences are independent over the complex numbers. The six tetrads are disjoint, so these are genuine projected difference coordinates.", DescribeRole.Theorem),
            Node("claim-17", "tetrad_bijective", "The original coordinates are exhausted",
                "The map from the six ordered tetrads and their four entries to Fin 24 is bijective. The construction therefore uses every original Golay coordinate exactly once and does not replace the lattice by a direct sum lattice.", DescribeRole.Theorem),
            Node("claim-18", "current_ne_zero", "One current for every regular probe",
                "The last difference-coordinate functional is nonzero on every gamma. Its values are B on complementary-axis rows, 2B on the first anchor, (1+s)/2 on the second anchor, and A on the final row. Explicit inverse identities certify nonvanishing after the complex lift.", DescribeRole.Theorem),
            Node("claim-19", "exteriorRow", "Actual exterior-dual rows",
                "The Cartan coordinate carrier is complex twelve-space, dual to the projected difference coordinates. Each actual integer preimage defines a covector through the established projection chart. Apply exteriorPower.pairingDual to the exterior product of the alpha and gamma covectors. The resulting row evaluates on x wedge y as a(x)b(y)-a(y)b(x). This uses exterior duality; it does not restrict the Leech bilinear pairing to one eigenspace, where that restriction vanishes.", DescribeRole.Definition),
            Node("claim-20", "exteriorRow_coordinates", "The exterior rows give the coefficient matrix",
                "Evaluating each exterior-dual row on the increasing coordinate wedges gives exactly the lifted regular coefficient matrix. The correspondence uses the determinant formula for exteriorPower.pairingDual, with the actual alpha and gamma preimages.", DescribeRole.Theorem),
            Node("claim-21", "exterior_rows_independent", "Nondegeneracy of all sixty-six exterior rows",
                "All sixty-six exterior-dual rows are linearly independent over the complex numbers, since evaluation sends them to the independent rows of the actual coefficient matrix.", DescribeRole.Theorem),
            Node("claim-22", "complex_coordinates_unique", "Uniqueness across all six tetrads",
                "If two twelve-coordinate vectors represent the same projected defect in every original ordered tetrad, they are equal. Local frame injectivity and the original tetrad indexing establish uniqueness for the entire chart.", DescribeRole.Theorem),
            Node("claim-23", "exteriorRowBasis", "A basis of the complete exterior dual",
                "The exterior square of complex twelve-space has dimension choose(12,2)=66, as does its dual. The sixty-six independent regular rows therefore form a basis of the complete exterior dual.", DescribeRole.Definition),
            Node("claim-24", "exterior_rows_separate", "No common invisible exterior vector",
                "Every regular row vanishes on an exterior vector if and only if that vector is zero. This follows from the basis of the complete exterior dual. A vertex-algebra realization, its twisted central character, the physical residue convention, normalization by a physical probe factor, and the original sewing map require additional realization bridges and are not supplied by this finite algebraic rank theorem.", DescribeRole.Theorem),
            Node("claim-25", "complex_projected_preimage", "The actual real defect followed by spectral projection",
                "For every integer preimage, lifting the normalized projected preimage to the complex numbers equals applying the complex spectral projection to the actual real vector castLinear(x)-cubic(castLinear(x)), divided by four. This equality directly connects the characteristic-zero projection chart to the existing cubic operator and the original integer vector.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string heading, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
