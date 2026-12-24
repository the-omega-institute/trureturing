using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class IntegralKernelLinearityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite weighted linearity of the Lebesgue integral-kernel operator.",
        H("Finite weighted sums of integral kernels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kernel-op-weighted-sum"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity.kernelOp_weighted_sum"),
                H("Weighted sums of kernels and operators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite family of square-integrable complex kernels on the product of two Lebesgue lines, the operator of a weighted sum is the same weighted sum of the individual operators. For each input in complex L², the section integrands are integrable almost everywhere, and the finite sum can be interchanged with the section integral."))),
                DescribeRole.Theorem))));
}
