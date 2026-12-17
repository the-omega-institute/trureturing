using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel;

internal sealed class CompositionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition of square-integrable integral kernels over an s-finite measure.",
        H("Composition of integral-kernel operators"),
        Blocks(Describe.Lean(
            DescribeId.Create("integral-kernel-op-comp"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.integralKernelOp_comp"),
            H("Composition of square-integrable kernels"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let μ be an s-finite measure on X and let K, F, and G be complex kernels "
                    + "in L² of the product measure. If K(x, y) equals the integral of "
                    + "F(x, t) G(t, y) with respect to μ for product-almost every (x, y), "
                    + "the operator with kernel K equals the operator with kernel F composed "
                    + "after the operator with kernel G.")),
                Paragraph(Text(
                    "For almost every x, the section F(x, ·) belongs to L². Testing the "
                    + "composition on f in L², Hölder's inequality makes the product of G "
                    + "with the separated factor F(x, t) f(y) integrable. Fubini then "
                    + "interchanges integration in t and y."))),
            DescribeRole.Theorem))));
}
