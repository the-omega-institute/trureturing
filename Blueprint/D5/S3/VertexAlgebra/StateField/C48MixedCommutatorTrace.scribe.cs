using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedCommutatorTraceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48MixedCommutatorTrace.";

    private static DocumentBlock Result(string id, string selector, string title, string statement,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("c48-mixed-commutator-" + id), DeclarationHandle.Create(Source + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mixed ordinary commutator traces at central charge 48",
        H("Mixed ordinary commutator traces at central charge 48"),
        Blocks(
            Paragraph(Text("Work in a complex graded state-field vertex algebra. Ordinary mode j is the coefficient of z^(-j-1). The states a, b and r lie in grades three, three and five. Write β = form(r₄a, b). The trace identities use finite-dimensional nonnegative grades. The normalized lower-grade data identify grades zero and two with the vacuum and conformal lines and give their squared norms 1 and 24 in the symmetric bilinear form.")),
            Result("first-word", "firstTrace", "The first cubic word",
                "Take the trace of b₂ a₃ r₃ on grade three. From right to left the word goes through grades four, three and three.", DescribeRole.Definition),
            Result("first-primary", "firstPrimaryTrace", "Compression to grade-three primaries",
                "Use the Virasoro splitting of grade three into the kernel of the L₃ vacuum coordinate and the vacuum descendant line. Include the kernel, apply the first cubic word, and project back before taking the trace. When grade one vanishes, the kernel is the primary summand.", DescribeRole.Definition),
            Result("second-word", "secondTrace", "The second cubic word",
                "Take the trace of r₄ a₁ b₃ on grade four. From right to left the word goes through grades three, four and four.", DescribeRole.Definition),
            Result("mixed-readout", "mixedPairWard", "The mixed pair readout",
                "For each j from 0 through 3, reduce the grade-three two-zero-mode trace of b and a_j r to the sum of the zero-mode traces of b_(i−1)(a_j r), weighted by binomial(2, i) for i from 0 through 2, minus the two ordered lower-grade pair traces at each of grades two and zero. Sum these expressions with weights binomial(3, j).", DescribeRole.Definition),
            Result("exchange-readout", "exchangedPairWard", "The exchanged pair readout",
                "For each j from 0 through 3, apply the ordinary torus trace expression at grade three to r and b_j a. Sum with weights binomial(3, j). The torus expression includes the binomial-weighted iterate and all lower-grade corrections.", DescribeRole.Definition),
            Result("nested-readout", "nestedWard", "The nested one-point readout",
                "Sum the ordinary zero-mode traces of b_k(r_j a) on grades three and two for 0 ≤ j ≤ 4 and 0 ≤ k ≤ 3 with weights binomial(4, j) binomial(3, k).", DescribeRole.Definition),
            Result("vacuum-block", "first_trace_eq_primary", "Vanishing of the grade-three vacuum diagonal",
                "Assume the central-charge-48 Virasoro relations, the normalized lower grades and the weight-five odd-primary mode laws for r. The vacuum commutator with L₋₃ expresses r₃L₋₃𝟙 through r₃𝟙 and r₀𝟙, both zero by creativity. The first word thus factors through the projection onto the kernel of the L₃ vacuum coordinate. Rectangular trace cyclicity identifies its full trace with the compression to this kernel."),
            Result("first-reduction", "first_trace_eq", "Reduction of the first cubic trace",
                "Assume the normalized lower grades, vanishing of grade one and the weight-five odd-primary mode laws for r. The reverse term in [a₃,r₃] vanishes because r₃ kills the grade-two conformal line. The remaining Borcherds sum gives the mixed pair readout."),
            Result("second-reduction", "second_trace_eq", "Reduction of the second cubic trace",
                "Assume the normalized lower grades, vanishing of grade one and the weight-three odd-primary mode laws for a and b. Cycle the trace to grade three and commute the raising operators. The nested term reduces to one-point traces on grades three and two because the next reverse term factors through grade one. The exchanged pair contributes its torus readout. The conformal-line return contributes −3β/8 by the odd-primary adjoint and the conformal norm."),
            Result("ward-values", "WardReadouts", "Hypotheses on the scalar Ward values",
                "The three scalar readout hypotheses are mixed pair = (27175/12)β, exchanged pair = 82β and nested one-point = (−2623459/24)β. The full exchanged contribution including the conformal return is (653/8)β. Justifying the three scalar readouts from the VOA, including the grade-three trace-design input used in the vacuum Ward calculation, remains open in this formalization.", DescribeRole.Definition),
            Result("exterior-overlap", "rhoCstar_comp_M", "The mixed contraction on the exterior square",
                "Let P and R be subspaces in grades three and five with the odd-primary mode laws above. Assume the normalized lower grades, vanishing grade one, finite-dimensional nonnegative grades and a finite-dimensional P with nondegenerate bilinear form s. Let Q have bilinear form q and R have bilinear form t. Take maps ρ_C and D from the exterior square of P into Q and R respectively, and M from R into Q. For every a,b in P and r in R, assume β = t(r,D(a∧b)), the three scalar Ward values, and the two signed block expansions. The first trace must equal (825/8)β − Z(a,b,r). The second must equal q(Mr,ρ_C(a∧b))/2 + 4Z(a,b,r) − (1625/6)β. Combining the two actual ordinary trace reductions eliminates Z and gives q(Mr,ρ_C(a∧b)) = −200625β. Testing on decomposable wedges then proves ρ_C* M = −200625 D* using the nondegenerate determinant form induced by s. The coupling identification and the signed block expansions are hypotheses for the exterior identity. The grade-three vacuum-diagonal calculation proves one vanishing block independently of their remaining terms. The existence of an extremal holomorphic VOA of central charge 48 remains open."))));
}
