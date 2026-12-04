using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class PhysicalAttainerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual evaluated covariance attainer carries both supported source conditions.",
        H("One attaining original and its canonical factors"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-same-witness-physical-canonical-attainer"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/PhysicalAttainer.exists_physical_canonical_attainer"),
            H("No independently fitted modulus or channel"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For any finite complex complementary "
                + "space, fix real h, Hermitian B and two-column F,K,W0. "
                + "Assume W0 W0*=F F* and the full complex cancellation "
                + "equation for W0. There exists an actual compatible W "
                + "attaining the explicitly evaluated real two-row Gram "
                + "radical, with Q(A(W))=Q(A(W0)). For this SAME W, take "
                + "P=Q(A(W0)), its genuine spectral supported inverse "
                + "Pdagger, its support projection s, and the literal "
                + "reconstructed Hermitian components H_a(W). Then both "
                + "H_a s=H_a=s H_a hold. The canonical V_a=H_a Pdagger "
                + "satisfy s V_a=V_a=V_a s, V_a P=H_a=P V_a*, and "
                + "sum_a V_a* V_a=s. The positive square root is the actual "
                + "input modulus. No actual modulus, canonical factor, "
                + "maximizer, normer, full-rank condition or nonzero "
                + "eigenvalue is supplied as an extra assumption."))),
            DescribeRole.Theorem))));
}
