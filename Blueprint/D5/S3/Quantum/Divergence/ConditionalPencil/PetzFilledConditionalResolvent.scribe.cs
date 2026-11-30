using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ConditionalPencil;

internal sealed class PetzFilledConditionalResolventDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The kernel-filled conditional resolvent integral.",
        H("The kernel-filled conditional resolvent integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-shifted-integrand"),
                DeclarationHandle.Create(Module + ".integral_shiftedIntegrand"),
                H("The joint trace-log pairing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "Let X be positive semidefinite and Y positive definite on any finite complex matrix "
                        + "space. Let E be the orthogonal projection onto ker X. On column vectorization the pencil "
                        + "A(v) acts as M ↦ YM + vM(X+E). The difference between the real Hilbert–Schmidt pairing "
                        + "of X against A(v)⁻¹X and Re Tr(X)/(1+v) is absolutely integrable on v>0. Its integral is "
                        + "Re Tr[X(log X−log Y)]. The kernel columns contribute zero. The other terms integrate in "
                        + "a mixed eigenbasis of Y and X."))),
                DescribeRole.Theorem))));
}
