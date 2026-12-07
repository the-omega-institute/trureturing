using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class CoincidentGaugeKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compute the kernel when two auxiliary gauge roots coincide off the physical spectrum.",
        H("The rank defect at a shared gauge root"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kernel-rank-defect"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CoincidentGaugeKernel.kernel_rank_defect"),
                H("Residual rank measures the missing polarizations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a shared auxiliary root, use complementary coordinates for the gauge directions. The ungauged physical block P is an isomorphism and the gauge-fixed symbol maps a physical and gauge pair (x, g) to (P x + A C x, 0). The residual map D on the gauge space is the identity plus C composed with the inverse of P and with A.")),
                    Paragraph(Text("Over a division ring, with the gauge space finite dimensional, the nullity of the gauge-fixed symbol plus the rank of D is twice the dimension of the gauge space. The physical modules themselves need no finite-dimensional hypothesis.")),
                    Paragraph(Text("The kernel consists of the free gauge component and the compatible gauge-condition amplitude c = C x. Given c in the kernel of D, the unique corresponding physical component is the negative of the inverse of P applied to A c. This identifies the symbol kernel with the product of the residual kernel and the gauge space. Rank–nullity applied to D gives the stated count."))),
                DescribeRole.Theorem)
        ), []));
}
