using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class KernelProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual full complex cancellation kernel has the genuine spectral Gram projector.",
        H("Realification without losing either complex equation"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-actual-spectral-cancellation-projector"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/KernelProjection.source_kernel_spectral_projection"),
            H("The actual four-dimensional real Gram and its supported inverse"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Fix any finite complex complementary "
                + "index type I and the SAME real h, complex blocks B and "
                + "two-column covariance factor F used in the source "
                + "cancellation map. Let M be the real matrix with columns "
                + "obtained by applying that SAME map to the four standard "
                + "real spinors, retaining both real and imaginary entries "
                + "of every complex output coordinate. The real matrix "
                + "kernel equals the full complex source kernel in BOTH "
                + "directions. For G=M transpose times M, let Gdagger be "
                + "the genuine spectral inverse, zero on zero eigenvalues. "
                + "The actual orthogonal projector onto the source kernel "
                + "is exactly I-Gdagger G, as a real operator on the "
                + "four-dimensional spinor space. Both singular and zero "
                + "Grams are included; no inverse is taken on a kernel and "
                + "no independently fitted positive Gram or channel is used."))),
            DescribeRole.Theorem))));
}
