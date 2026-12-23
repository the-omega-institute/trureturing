using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ConditionalPencil;

internal sealed class PetzFilledPencilTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integrable tails for the physical filled pencil.",
        H("Integrable tails for the physical filled pencil"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("annihilate-kernel-projection"),
                DeclarationHandle.Create(Module + ".mul_kernelProjection_eq_zero"),
                H("Annihilation of the kernel projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let X and M be complex matrices on a finite index type, and let X be Hermitian. "
                    + "If M annihilates every vector annihilated by X, then the product of M with the "
                    + "orthogonal projection onto the kernel of X is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-segment-common-kernels"),
                DeclarationHandle.Create(Module + ".physical_segment_common_kernels"),
                H("Constant kernels along the segment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "Let X and R be positive semidefinite on a finite bipartite space with both index types "
                        + "nonempty. Assume ker X ⊆ ker R. For 0≤t<1, the kernels of X and X+t(R−X) agree. The same "
                        + "equality holds for their right partial traces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-square-integrand"),
                DeclarationHandle.Create(Module + ".physical_squareIntegrand"),
                H("Physical residual and square bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For the same pair and each δ>0, form Y=(Tr_E X+E_ret)⊗I and Z=(Tr_E(R−X))⊗I, where E_ret "
                        + "projects onto the kernel of Tr_E X. There are nonnegative real constants K and C. For "
                        + "v≥1 the full pencil residual has Euclidean norm at most K/v. The inverse quadratic "
                        + "remainder has absolute value at most C/v³ for v≥1 and 0≤t≤1−δ. At each such t it is "
                        + "absolutely integrable on the positive axis."))),
                DescribeRole.Theorem))));
}
