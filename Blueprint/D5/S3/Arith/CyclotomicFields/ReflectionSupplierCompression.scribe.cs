using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionSupplierCompressionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted rotation annihilation and the two-supplier test.",
        H("Weighted rotation annihilation and the two-supplier test"),
        Blocks(
            Describe.Lean(DescribeId.Create("centered-transfer-kills-weighted"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.centered_transfer_kills_weighted"),
                H("The centered transfer kills the weighted rotation operator in characteristic p"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field F of prime characteristic p mapped into a commutative characteristic-p ring, let xy=1 and x^p=1. The shifted positive nested rotation sum x^h weighted(x,p), multiplied by x+y−2, is zero. The proof reuses the prime trace polynomial and factors the centered transfer as y(x−1)²."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reduced-comb-kills-centered"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.reduced_comb_kills_centered"),
                H("The reduced integral operator annihilates the centered transfer ideal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose an additive reduction red of the integral carrier intertwines S with multiplication by x. The original nested operator comb reduces to x^h weighted(x,p)·red(b). In the characteristic-p ring with xy=1 and x^p=1, whenever red(b) lies in the principal image of multiplication by x+y−2, this reduction of comb is zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-certified-reflection-suppliers"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_reflection_suppliers"),
                H("Two nondegenerate columns certify the reduced integral supplier under the centered-kernel condition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the foregoing rotation and reduction hypotheses, suppose the supplier is linear over F and equals the reduction of the original integral comb. Suppose the two linear jet readouts have a common kernel whose reduction lies in the centered transfer ideal. Then the actual reduced integral operator annihilates that kernel. For two columns z,w with nonzero readout determinant, a target lies in the supplier image exactly when it is an F-linear combination of supplier(z),supplier(w). The domain at this step is the characteristic-p reduced module. The arithmetic application must identify the two local readouts, prove the centered-kernel hypothesis, lift its elements to eligible reflection-fixed integral units, and identify the reduced operator with the global Kummer test. A singular selected pair leaves the certificate unresolved."))), DescribeRole.Theorem))));
}
