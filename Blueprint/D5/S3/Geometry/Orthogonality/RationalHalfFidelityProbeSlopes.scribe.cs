using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class RationalHalfFidelityProbeSlopesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Orthogonality/RationalHalfFidelityProbeSlopes";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two rational slopes 1 and 2 per coordinate plane, together with the axes, determine the all-input half-fidelity equation.",
        H("Two-slope tests for rational half fidelity"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-half-fidelity-probe-slopes"),
            DeclarationHandle.Create(Module + ".finite_test"),
            H("The finite two-slope criterion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let A be any matrix on a positive-dimensional finite rational coordinate space "
                    + "with the ordinary dot product. Its readout at x is (x·Ax, Ax·Ax). The half-fidelity "
                    + "test is the polynomial equation 2(x·Ax)²=(x·x)(Ax·Ax). It is defined at every "
                    + "rational input, including zero, and applies to singular matrices.")),
                Paragraph(Text("Fix a numbering of the coordinates and take nonzero rational slopes p and q "
                    + "with (1+p²)(1+q²) a nonsquare in ℚ. Equal slopes would give the square (1+p²)². "
                    + "The identity (1+p²)(1+q²)=(p+q)²+(pq−1)² also excludes pq=1. The equation holds at every "
                    + "input if and only if it holds on the axes eᵢ and on eᵢ+p eⱼ and eᵢ+q eⱼ once "
                    + "per pair i<j. The choice p=1 and q=2 also gives an unconditional finite test, "
                    + "since the norm product is the rational nonsquare 10.")),
                Paragraph(Text("The scheme gives n² distinct projective directions in dimension n. Label the "
                    + "axis eᵢ by (i,i) and the two probes on i<j by (i,j) and (j,i). The nonzero "
                    + "coordinate positions distinguish the axes and the coordinate pairs. Within each "
                    + "pair the coefficient of eᵢ is 1, so the two different slopes give different "
                    + "directions. This supplies a sufficient count in general dimension.")),
                Paragraph(Text("On the plane for i<j, let a and b be the corresponding diagonal entries of A "
                    + "and let s=(Aᵢⱼ+Aⱼᵢ)/2. The two axis equations cancel the constant and quartic "
                    + "coefficients of the half-fidelity defect. Eliminating the other coefficients "
                    + "using the two slopes gives "
                    + "((pq−1)(a−b)−2(p+q)s)²=4(1+p²)(1+q²)s². Thus s=0 by the rational nonsquare "
                    + "hypothesis. Since pq≠1, a=b, and the mixed entry of AᵀA is zero. The probe uses "
                    + "the full norm of Ax even when Ax leaves the coordinate plane.")),
                Paragraph(Text("These identities recover the half-fidelity equation at every slope on each "
                    + "coordinate plane. In particular they supply the slope readings 1, −1 and 2 "
                    + "required by the existing finite characterization. Its readout formula gives "
                    + "the all-input equation.")),
                Paragraph(Text("A zero slope repeats an axis. In the rational plane this leaves at most "
                    + "three distinct projective directions, and the planar lower bound supplies an invertible "
                    + "counterexample for every such family. If the squared-norm product is allowed to be "
                    + "a square, the slopes 1 and −1 can fail: the matrix with rows (1,1) and (1,−1) "
                    + "has zero polynomial defect at both axes, (1,1) and (1,−1). At (1,2) its "
                    + "defect is −48. The nonsquare criterion is sufficient for the general test.")),
                Paragraph(Text("The nonsquare argument assumes exact rational readings. For slopes 1 and 2, "
                    + "the discriminant equation reduces to (a−b−6s)²=40s². Over the reals that equation "
                    + "allows s≠0. With a measurement tolerance, the rational points x/y generated from "
                    + "(19,3) by (x,y)↦(19x+120y,3x+19y) have (x/y)²−40=1/y² tending to zero. "
                    + "A numerical matrix error bound requires separate estimates for the chosen readings.")),
                Paragraph(Text("The matrix-gate question originates in the book research. The independent "
                    + "variable-slope derivation and its runnable Lean proofs supply the two-slope result "
                    + "here. The native three-slope result supplies the all-input readout formula. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407542713 "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7409880594 "
                    + "https://github.com/the-omega-institute/trureturing/pull/39725")),
                Paragraph(Text("The planar research proves that four is the exact minimum for fixed "
                    + "nonadaptive tests in dimension two. Its determinant construction gives an invertible "
                    + "rational counterexample for any fixed set of at most three directions. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7409791215 "
                    + "https://github.com/the-omega-institute/trureturing/issues/39740"))),
            DescribeRole.Theorem))));
}
