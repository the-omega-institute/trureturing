using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class CompatibleFiberDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/QuadraticModulus/CompatibleFiber";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual Hermitian block squares preserve their quadratic modulus on a compatible covariance fiber.",
        H("Hermitian blocks with a common covariance"),
        Blocks(
            Paragraph(Text("Let I be any finite index type, including the empty type. "
                + "On Unit+I define H(h,B,w)=[[h,w*],[w,B]], where h is real, "
                + "B is a complex I-by-I matrix and w is a complex I-vector. "
                + "For two columns W, C(W)=WW* is a square matrix on I. "
                + "Its rank is at most two; this restricts neither the ambient source "
                + "nor its modulus. For two real scalars h and two matrices B, "
                + "L(W)=sum_a(B_a w_a+h_a w_a) is a full complex vector. "
                + "The compatible fiber consists of W with C(W)=C and L(W)=0. "
                + "Its definition contains no objective bound or assumed optimizer.")),
            Entry("hermitianBlock_isHermitian", "Actual Hermitian components",
                "For every real h, Hermitian B and arbitrary complex w, "
                + "the full block H(h,B,w) is Hermitian. Both opposite cross blocks "
                + "are retained as adjoints of the same complex column. This "
                + "assertion also holds for arbitrary index types without finiteness "
                + "or decidable equality."),
            Entry("blockSquareSum_eq_of_covariance_cancellation", "The same full square",
                "For any two real scalars h, two Hermitian matrices B on I, "
                + "and arbitrary complex I-by-two arrays W and W0, suppose "
                + "C(W)=C(W0) and L(W)=L(W0). Then sum_a H(h_a,B_a,w_a)^2 "
                + "equals sum_a H(h_a,B_a,w0_a)^2 as full matrices on Unit+I. "
                + "The common cancellation value need not be zero. The scalar "
                + "block uses the trace of the SAME covariance, the lower-left "
                + "block uses the full cancellation vector, and the plane block "
                + "uses sum_a B_a^2+C. Hermiticity determines the remaining block."),
            Entry("compatibleFiber_square", "An actual compatible source",
                "For every finite I, real h, Hermitian B and actual initial W0 "
                + "with L(W0)=0, each W in the compatible fiber at C(W0) has "
                + "exactly the initial full Hermitian square sum. No positivity "
                + "or invertibility assumption on the covariance is added."),
            Entry("blockSquareSum_eq_iff_covariance_cancellation", "Both directions of the square constraints",
                "For every finite I, two real h, two Hermitian B and arbitrary "
                + "complex W,W0, equality of the full block square sums is "
                + "equivalent to BOTH C(W)=C(W0) and L(W)=L(W0). The plane "
                + "block recovers the full matrix covariance, and the lower-left "
                + "block recovers the full complex cancellation vector."),
            Entry("compatibleFiber_iff_square", "The exact fixed-square fiber",
                "With the same data and L(W0)=0, membership in the compatible "
                + "fiber at C(W0) is equivalent to equality of the full square "
                + "sum with that of W0. No covariance-only relaxation is used."),
            Entry("trace_hermitianBlock", "Trace of the actual block",
                "For every finite I, real h, arbitrary complex matrix B and "
                + "complex vector w, Tr H(h,B,w)=h+Tr B. No Hermiticity "
                + "assumption on B is needed for this trace identity."),
            Paragraph(Text("For an arbitrary complex square matrix A define "
                + "Q(A) as the positive continuous-functional-calculus square root "
                + "of (A* A+A A*)/2. For the block data put "
                + "A(W)=H(h_0,B_0,w_0)+i H(h_1,B_1,w_1). The matrix order "
                + "and functional calculus use the full ambient operator carrier.")),
            Entry("quadraticModulus_blockOriginal", "The quadratic modulus of the reconstruction",
                "For every finite I, two real h, two Hermitian B and arbitrary "
                + "complex W, Q(A(W)) is the positive square root of "
                + "sum_a H(h_a,B_a,w_a)^2. The imaginary cross terms cancel "
                + "in the two original adjoint products. Normality is not assumed."),
            Entry("blockOriginal_trace_eq", "Original complex trace is preserved",
                "For all finite I, real h, arbitrary two complex B and arbitrary "
                + "complex W,W0, Tr A(W)=Tr A(W0). Both component diagonal "
                + "blocks are fixed while the coupling changes."),
            Entry("compatibleFiber_modulus", "The same actual input modulus",
                "For every finite I, real h, Hermitian B, initial W0 with "
                + "L(W0)=0, and W in the compatible fiber at C(W0), "
                + "Q(A(W))=Q(A(W0)). This is equality of actual complex input "
                + "moduli, including singular and zero matrices, without whitening "
                + "or a free covariance realization."))));

    private static DocumentBlock Entry(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("quadratic-fiber-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
