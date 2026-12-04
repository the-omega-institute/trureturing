using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class RationalHalfFidelityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Orthogonality/RationalHalfFidelity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact coordinate probes characterize invertible rational matrices of uniform half fidelity.",
        H("Rational matrices of uniform half fidelity"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-half-fidelity-characterization"),
            DeclarationHandle.Create(Module + ".characterization"),
            H("Classification, finite tests, powers, and dimension"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let A act on a positive-dimensional finite rational coordinate space with the "
                    + "ordinary dot product. The readout at x is the pair (x·Ax, Ax·Ax). For invertible A and "
                    + "nonzero x, squared normalized overlap one half is equivalent to "
                    + "2(x·Ax)²=(x·x)(Ax·Ax). The polynomial equation also holds at zero and the theorem "
                    + "quantifies over every rational vector, including zero.")),
                Paragraph(Text("For invertible A, the universal equation holds exactly when A=λ(I+J) for a nonzero rational λ and "
                    + "a rational matrix J with Jᵀ=−J and J²=−I. The scalar is the common diagonal entry of A. "
                    + "The origin in the Lean statement supplies one coordinate from which to read that entry.")),
                Paragraph(Text("Fix any numbering of the coordinates. Test the axes eᵢ and, once per unordered "
                    + "pair i<j, the vectors eᵢ+t eⱼ at t=1, −1, and 2. These tests are equivalent to the "
                    + "matrix identities A+Aᵀ=2λI and AᵀA=2λ²I with λ the chosen diagonal entry, together "
                    + "with the predicted readout (λ(x·x), 2λ²(x·x)) on every rational x. "
                    + "The finite criterion applies to singular matrices as well.")),
                Paragraph(Text("On a coordinate plane, the axis tests remove the constant and quartic terms "
                    + "from the fidelity defect. The three nonzero slopes then determine the three remaining "
                    + "coefficients. If a and b are the two diagonal entries and s is half the sum of the two "
                    + "off-diagonal entries, the resulting equations give (a−b)s=0 and (a−b)²=4s². "
                    + "Thus a=b and s=0, and the cross term of the Gram matrix AᵀA vanishes. The resulting "
                    + "matrix identities evaluate the probe at arbitrary x and recover the universal equation.")),
                Paragraph(Text("Invertibility gives λ≠0 because AᵀA is invertible. Subtracting the identity "
                    + "from A/λ gives J. The transpose and Gram identities give Jᵀ=−J and J²=−I, and these "
                    + "conditions also recover both identities. The zero matrix illustrates the role of "
                    + "invertibility in the nonzero-scale conclusion.")),
                Paragraph(Text("The square satisfies A²=2λ²J, so the dot product x·A²x vanishes for every x. "
                    + "Squaring again gives A⁴=−4λ⁴I. Taking determinants of J²=−I gives "
                    + "(det J)²=(−1)ⁿ, which rules out odd dimension over ℚ. In even dimension pair the "
                    + "coordinates and use the quarter-turn with columns (0,1) and (−1,0) on each pair. "
                    + "Then I+J is invertible with inverse (I−J)/2 and realizes the required fidelity.")),
                Paragraph(Text("The request and its independent coordinate-plane replay supply the statement "
                    + "and proof provenance. "
                    + "https://github.com/the-omega-institute/trureturing/issues/39703 "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407542713 "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407863300"))),
            DescribeRole.Theorem))));
}
