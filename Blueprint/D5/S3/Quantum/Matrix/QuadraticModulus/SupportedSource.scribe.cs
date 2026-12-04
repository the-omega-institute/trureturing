using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class SupportedSourceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual square equation supplies both kernel crosses before the genuine spectral supported inverse.",
        H("Canonical source factors, including a singular modulus"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-actual-canonical-supported-source"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/SupportedSource.actual_canonical_source_identities"),
            H("Both Hermiticity products and the stacked Gram"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let K be any RCLike scalar field (including R and C), n any finite index type, P a Hermitian "
                + "K-valued n-by-n matrix, and H0,H1 Hermitian K-valued matrices "
                + "with H0 squared plus H1 squared equal to P squared. Define "
                + "Pdagger by the spectral function t maps to inverse t, with "
                + "inverse zero equal to zero. Define s by the spectral "
                + "function which is zero at zero and one elsewhere. "
                + "The joint square identity first proves H_a s=H_a=s H_a. "
                + "Consequently V_a=H_a Pdagger satisfies s V_a=V_a=V_a s, "
                + "V_a P=H_a=P V_a*, and sum_a V_a* V_a=s. "
                + "No full-rank assumption, inverse on the kernel, fitted "
                + "channel or independent Kraus normalization is used. "
                + "The support crosses come from the positive joint Gram "
                + "of H_a(1-s), before supported inversion. The spectral "
                + "definition fixes all zero and repeated eigenvalue cases."))),
            DescribeRole.Theorem))));
}
