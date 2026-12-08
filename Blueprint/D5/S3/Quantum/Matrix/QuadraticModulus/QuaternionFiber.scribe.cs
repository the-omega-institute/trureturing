using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class QuaternionFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full complex covariance factors retain their common phase and real quaternion cancellation.",
        H("Phase-quaternion coordinates of the compatible fiber"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-phase-quaternion-fiber"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/QuaternionFiber.compatibleFiber_iff_phase_quaternion"),
            H("An exhaustive complex parametrization"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let I be any finite index type, h two real "
                + "scalars, B two arbitrary complex I-by-I matrices, and F,W "
                + "complex I-by-two arrays. Put C(F)=FF* and "
                + "L(W)=sum_a(B_a w_a+h_a w_a). Then C(W)=C(F) and L(W)=0 "
                + "if and only if there are a complex z of norm one and "
                + "q in R^4 with sum_j q_j^2=1 such that "
                + "L(F J(q))=0 and W=z F J(q). Here "
                + "J(q)=[[q0+i q1,q2+i q3],[-q2+i q3,q0-i q1]]. "
                + "The entire complex cancellation vector vanishes, not just "
                + "a collection of selected minors or real parts. "
                + "Equal Gram matrices of W* and F* supply one unitary on "
                + "the two-column space, including all deficient ranks. "
                + "A determinant square root separates its common complex "
                + "phase. The public spin-cover action and determinant "
                + "identity supply normalized quaternion coordinates for "
                + "the remaining determinant-one unitary. No injectivity "
                + "assumption on F and no ambient rank-two restriction is "
                + "made. With Hermitian B, the separate block-square theorem "
                + "then gives actual original-source reconstruction."))),
            DescribeRole.Theorem))));
}
