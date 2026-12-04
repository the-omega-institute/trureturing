using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class SchattenDualityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite real Schatten dual tests are constructed from the same actual singular decomposition.",
        H("Direct finite-exponent trace duality and normers"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-finite-interior-schatten-normer"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/SchattenDuality.exists_interior_unitBall_normer"),
            H("A normer is constructed, including at the zero matrix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let I be any finite index type and A "
                + "any complex I-by-I matrix. For every real p greater "
                + "than one put q=p/(p-1). There exists a complex matrix "
                + "Y with Schatten q-norm at most one and "
                + "Re Tr(Y* A) equal to the Schatten p-norm of A. "
                + "For A nonzero, choose its actual singular decomposition "
                + "A=U diag(s) V*. With r the Schatten p-norm of A, "
                + "take Y=U diag((s/r)^(p-1)) V*. Its q-norm equals "
                + "one and its pairing equals r. All zero singular "
                + "values remain included in the diagonal; no inverse "
                + "is taken there. For A=0 take Y=0, with dual norm "
                + "zero and pairing zero. The companion finite Holder "
                + "statement says Re Tr(Y* Z) is at most the q-norm of "
                + "Y times the p-norm of Z whenever p,q are strictly "
                + "positive real numbers satisfying 1=1/q+1/p. "
                + "The finite product inequality is used with product "
                + "exponent one; infinity is not substituted into it."))),
            DescribeRole.Theorem))));
}
