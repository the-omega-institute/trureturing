using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class FiberSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/QuadraticModulus/FiberSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual complex source fixes a cancellation kernel whose projected Gram gives an attained support value.",
        H("The source-specific projected Gram"),
        Blocks(
            Paragraph(Text("Let I be a finite index type, h two real scalars, "
                + "B two complex I-by-I matrices and F,K complex I-by-two arrays. "
                + "On the real Euclidean space R^4 define J in the phase-quaternion "
                + "coordinates and M(q)=sum_a(B_a+h_a I)(F J(q))_a. "
                + "Its kernel Z retains the entire complex-vector equation. "
                + "Let r and t be the real Riesz representatives of the real "
                + "and imaginary parts of f(q)=Tr(K* F J(q)). Project both "
                + "rows orthogonally to the SAME Z, obtaining rZ and tZ. "
                + "The evaluated number MC is "
                + "sqrt((a+c+sqrt((a-c)^2+4b^2))/2), where "
                + "a=norm(rZ)^2, b=inner(rZ,tZ), c=norm(tZ)^2. "
                + "Neither row nor the covariance is fitted independently.")),
            Entry("sourceCancellationMap_apply", "The full real-linear cancellation map",
                "For all such h,B,F and every real Euclidean q, the real-linear "
                + "sourceCancellationMap evaluates to the full complex vector "
                + "blockCancellation(h,B,F J(q)). Taking its real kernel "
                + "therefore imposes every real and imaginary cancellation coordinate."),
            Entry("source_kernel_pairing_bound", "A unit kernel input",
                "For every unit q in Z, norm(Tr(K* F J(q)))<=MC. "
                + "The orthogonal projection identity preserves both actual "
                + "observations at q, and the two-row support theorem bounds "
                + "their joint complex modulus."),
            Entry("exists_source_kernel_attainer", "Attainment inside the same kernel",
                "If Z contains a point q0 of norm one, then there exists a "
                + "point q in that SAME kernel with norm one and "
                + "norm(Tr(K* F J(q)))=MC. The hypothesis is feasibility, "
                + "not a supplied maximizer. The zero value uses the direct "
                + "unit-point branch of the two-row construction."),
            Entry("source_kernel_feasible", "An actual original supplies feasibility",
                "For any actual initial array W0 with W0 W0*=F F* and "
                + "blockCancellation(h,B,W0)=0, Z contains a unit q. "
                + "The exhaustive phase-quaternion fiber parametrization gives "
                + "q with sum_j q_j^2=1; its Euclidean realization lies in Z. "
                + "No positive-rank or injectivity assumption on F is added."),
            Entry("exists_compatible_pairing_attainer", "An actual compatible complex factor",
                "For all h,B,F,K,W0 with W0 W0*=F F* and zero actual "
                + "cancellation of W0, there exists W in the compatible fiber "
                + "at F F* with Re Tr(K* W)=MC. A unit kernel attainer is "
                + "constructed first. One common complex phase then aligns "
                + "its actual pairing. If that pairing is zero, phase one is "
                + "used directly. This supplies a literal covariance factor, "
                + "rather than just a spectral eigenvector or free PSD point."),
            Entry("compatible_pairing_le_support", "Every actual factor obeys the same bound",
                "For all fixed h,B,F,K and every W in that compatible fiber, "
                + "Re Tr(K* W)<=MC. Its exhaustive phase-quaternion "
                + "representation places the unit q in the same Z. The real "
                + "part is bounded by the complex modulus; the phase has "
                + "norm one. The support data do not depend on W."),
            Entry("exists_same_modulus_attainer", "Physical same-modulus attainment",
                "If in addition each B_a is Hermitian, there exists W in the "
                + "same compatible fiber with Re Tr(K* W)=MC and "
                + "Q(A(W))=Q(A(W0)), where "
                + "A(W)=H(h_0,B_0,w_0)+i H(h_1,B_1,w_1). "
                + "The actual square equation gives equality of quadratic "
                + "moduli. No normality, invertibility, covariance rank or "
                + "real-matrix-field assumption is made. In particular a "
                + "singular or zero initial source remains in scope. "
                + "This support statement supplies no uniform nonnegative "
                + "price sign, original sharp norm constant or matching."))));

    private static DocumentBlock Entry(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("quadratic-source-support-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
