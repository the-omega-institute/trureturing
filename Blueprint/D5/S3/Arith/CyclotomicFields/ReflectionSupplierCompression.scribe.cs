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
            Describe.Lean(DescribeId.Create("two-certified-suppliers"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_suppliers"),
                H("Two nondegenerate readout columns certify the complete linear supplier search"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let U and V be vector spaces over a field, with two linear jet readouts on U and a linear supplier U→V. Suppose the readout determinant for z,w is nonzero and the supplier annihilates the simultaneous jet kernel. Then a target is in the supplier image exactly when it is an F-linear combination of the supplied images of z,w. The proof subtracts the unique two-column readout match to obtain a kernel element. The kernel inclusion is the explicit hypothesis. One way to prove it in the reflection application is to identify a genuine two-dimensional transfer quotient through which both readouts and the supplier factor. A singular selected pair leaves the two-unit certificate unresolved. No actual first-layer field unit or Wall–Sun–Sun prime is evaluated by these identities."))), DescribeRole.Theorem))));
}
