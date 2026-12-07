using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubdirectProducts;

internal sealed class BinaryCubeDetectorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary detection in a subdirect cube", H("Binary detection in a subdirect cube"),
        Blocks(
            Paragraph(Text("Write a cube element as (x,y,z). Let T be a subgroup of B cubed. " +
                "Assume that its first-third and second-third pair projections are onto. " +
                "The first-second pair projection is not required.")),
            Describe.Lean(
                DescribeId.Create("binary-cube-cancellation-to-additive"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/BinaryCubeDetector.cancellation_to_additive"),
                H("Cancellation forces a character"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose f takes values in ZMod 2 and f(x)+f(y)+f(z) vanishes " +
                    "on every tuple of T. Applying cancellation to the identity tuple gives " +
                    "f(1)=0. For arbitrary u and v, " +
                    "choose (x,1,u) and (1,y,v) independently from the two pair surjections. " +
                    "Cancellation gives f(x)=f(u) and f(y)=f(v). Their product (x,y,uv) belongs " +
                    "to T, so cancellation at this product gives f(uv)=f(u)+f(v). " +
                    "This step does not require finiteness."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-cube-exists-detected-tuple"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/BinaryCubeDetector.exists_detected_tuple"),
                H("Unbalanced support detects a tuple"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Now assume B is finite and f is nonzero. A cancelling f " +
                    "would be a homomorphism from B to the multiplicative type of ZMod 2. " +
                    "Nonzero means this homomorphism is onto. Mathlib's equal-fiber theorem " +
                    "identifies the size of its kernel with the size of the fiber f=1. " +
                    "The kernel-cardinality theorem therefore makes twice that support size " +
                    "equal to the order of B. If these numbers differ, some tuple in T has " +
                    "nonzero sum of its three f-values.")),
                    Paragraph(Text("No value of f at the identity is prescribed. Universal " +
                    "cancellation would force it to vanish there. The nonzero and support conditions rule out the zero character and balanced " +
                    "nonzero characters, respectively. No class sizes, class fusion, cyclic " +
                    "anomaly coefficients, or identification with a particular finite simple " +
                    "group are hypotheses supplied by this theorem. Such an application must " +
                    "establish those data and its connection to the readout separately."))),
                DescribeRole.Theorem))));
}
