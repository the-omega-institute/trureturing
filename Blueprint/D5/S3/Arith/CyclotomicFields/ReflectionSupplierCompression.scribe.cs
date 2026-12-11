using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionSupplierCompressionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two certified reflection units suffice for the golden norm supplier",
        H("Two certified reflection units suffice for the golden norm supplier"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-centered-transfer-annihilates-supplier"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.centered_transfer_kills_weighted"),
                H("The centered relative norm transfer vanishes in the Kummer supplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weighted rotation polynomial is the penultimate power of rotation minus one modulo the odd prime. Centered transfer is the second power times inverse rotation. On the actual reflection field, this transfer sends a unit to the relative norm of its rotate divided by its square. The written cyclotomic module attachment identifies the resulting global unit quotient as exactly two-dimensional."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-two-jets-normalized-product"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.jet_log_product"),
                H("Two normalized principal-unit jets add without cross terms"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At break one, a rotation difference raises maximal-ideal order by one. Its square kills both digits after sign normalization. Subtracting half the square of the first digit from the second turns multiplication modulo the cube of the maximal ideal into addition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-two-jet-certified-suppliers"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_suppliers"),
                H("An invertible jet readout certifies both directions of a two-unit supplier test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the two jets of two actual units are independent, the written rank-two quotient attachment makes them a basis, with no requirement to know the entire reflection-field unit lattice. Only the coefficients of these units need be searched. The resulting Kummer test is still in the global field, not in the completion; a singular jet matrix is inconclusive. The result does not exhibit an exceptional golden layer."))), DescribeRole.Theorem))));
}
