using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.PochhammerDeformation;

internal sealed class NegativeKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/PochhammerDeformation/NegativeKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Negative Zeros of the Product Kernel",
        H("Negative Zeros of the Product Kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("negativekernel-h"),
                DeclarationHandle.Create(Prefix + "H"),
                H("Pochhammer kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kth coefficient is k! times choose(d,k) times choose(e,k) divided by (a)_k, for k from zero to min(d,e)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("negativekernel-roots--h"),
                DeclarationHandle.Create(Prefix + "roots_H"),
                H("Every complex kernel root is strictly negative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0, symmetry reduces to d<=e. The dth derivative of x^(a+d-1)(1-x)^e on (0,1) is linked to H by a fractional linear change of variable and a nonvanishing factor. Repeated Rolle arguments supply d distinct negative roots, exhausting the degree. The kernel is constant when either degree is zero."))),
                DescribeRole.Theorem))));
}
