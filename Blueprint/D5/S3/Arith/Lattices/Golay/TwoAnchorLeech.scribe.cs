using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.Golay;

internal sealed class TwoAnchorLeechDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform reconstruction in the actual six Golay tetrads",
        H("Uniform reconstruction in the actual six Golay tetrads"),
        Blocks(
            Node("claim-1", "supports", "The literal original support formula",
                "The ordered tetrads are those of LeechCubicRotation, including (6,5,13,8) and the final tetrad (9,12,21,23). In group t<10, the nonterminal rows add the final tetrad's axis zero to axis two of the current frame when t is even, then to axes zero and one of each later nonterminal frame. The two anchor rows are the final tetrad's axis pairs (0,1) and (2,3). Group ten uses final axis two and first-frame axis zero. Each preimage is four times the sum of the two literal support axes.", DescribeRole.Definition),
            Node("claim-2", "literal_bijective", "The typed indexing is exact",
                "The explicit map from the uniform typed index at m=6 to pairs (t,k), with 0<=t<11 and 0<=k<11-t, is bijective. Anchor offsets are 9-t+k; the even singleton has offset zero; later-frame pair offsets are 2c+k-t-1. Thus every literal row and exterior column occurs exactly once.", DescribeRole.Theorem),
            Node("claim-3", "gamma_coordinates", "Coordinates from actual integer preimages",
                "The coordinate of the actual integer short vector, computed in the original tetrads and divided by four, equals the sum of the two supported four-axis chart coordinates. The coefficient algebra is the rational quadratic algebra with s squared equal to minus three, with a=(3+s)/4 and b=(1-s)/4.", DescribeRole.Theorem),
            Node("claim-4", "coefficient_actual", "Actual alternating coefficients",
                "Each coefficient is the two by two alternating determinant of the actual polarization and supported short-vector coordinates. This is the exterior coefficient convention e_t wedge gamma, with increasing exterior columns.", DescribeRole.Theorem),
            Node("claim-5", "forward_coefficient", "An exact specialization check",
                "For every typed row and column at m=6, applying the uniform forward map to the column's unit vector equals the literal support coefficient after the explicit reindexing. Lean checks these finite forward coefficients directly. No matrix identity is assumed and no stored sixty-six-row inverse is used.", DescribeRole.Theorem),
            Node("claim-6", "axis_chart", "The chart belongs to the actual cubic defect",
                "The projection is (3I-s(H+I))/6 for the existing literal Hadamard block H. The difference frame comprises projected defects of the first and last pairs of axes. Multiplying it by the transpose of the four-axis chart equals projection times (I-H/2). This checks all four axes and ties the coordinate chart to the existing cubic operator.", DescribeRole.Theorem),
            Node("claim-7", "actual_probes", "Actual lattice vectors and orthogonality",
                "The defect images of each actual polarization and supported short vector belong to the original RealLeech lattice, have squared norm twelve in its dot-over-eight pairing, and are orthogonal. The proof reuses LeechCubicRotation.short_probe and defect_orthogonal, with kernel-checked disjoint literal supports.", DescribeRole.Theorem),
            Node("claim-8", "actual_inverse_left", "Recover every actual complex coefficient",
                "Send s to the positive square root of three times i. The actual complex coefficient matrix, pulled back through the bijective typed indexing, has the uniform sparse formula as a left inverse on every complex coefficient vector. The entrywise support check supplies the matrix bridge; the arbitrary-dimension theorem supplies reconstruction.", DescribeRole.Theorem),
            Node("claim-9", "actual_inverse_right", "Recover every actual measurement",
                "The same formula is a right inverse on arbitrary complex measurements of the literal six-tetrad family. These are calibrated algebraic coefficient rows. A sharp sup-norm constant, physical scalar factors, a vertex-algebra realization and the sewing-amplitude metric are separate statements and are not proved here.", DescribeRole.Theorem),
            Node("claim-10", "exterior_coefficients", "The actual exterior pairing",
                "The actual exterior-dual row is the exterior pairing of the coordinate covectors of the literal polarization and supported integer short vector. Its evaluation on each increasing coordinate wedge equals the complex matrix entry after the checked typed reindexing. The proof uses Mathlib exteriorPower.pairingDual_ιMulti_ιMulti and the two by two determinant formula. It does not restrict the Leech metric to a single eigenspace.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string heading, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
