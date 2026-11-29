using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ConditionalPencil;

internal sealed class PetzFilledPencilRemainderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The pointwise filled-pencil remainder.",
        H("The pointwise filled-pencil remainder"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-inverse-square"),
                DeclarationHandle.Create(Module + ".affine_inverse_square"),
                H("The affine inverse square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For complex vectors x and g on a finite index space, let A and A+tC be positive definite "
                        + "for a real t. Set y=A⁻¹x and b=g−Cy. The inverse form at x+tg is the inverse form at x "
                        + "plus t times the C-form of y and twice the real pairing of y with b, plus t² times the "
                        + "(A+tC)⁻¹-form of b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-integrand-sub-eq-square"),
                DeclarationHandle.Create(Module + ".shiftedIntegrand_sub_eq_square"),
                H("Expansion at a fixed resolvent parameter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "Fix v≥0. Let X and X+tG be positive semidefinite with the same kernel, and let Y and "
                        + "Y+tZ be positive definite. Fill the common right kernel by its orthogonal projection E. "
                        + "Let W solve YW+vW(X+E)=X and set B=G−ZW−vWG. The difference of the shifted resolvent "
                        + "integrands equals t times Re Tr[Wᴴ(ZW+vWG)]+2 Re Tr(WᴴB)−Re Tr(G)/(1+v), plus t² times "
                        + "the inverse quadratic form of the perturbed filled pencil on B."))),
                DescribeRole.Theorem))));
}
