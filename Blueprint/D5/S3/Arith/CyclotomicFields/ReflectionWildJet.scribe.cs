using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionWildJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Read a reflection unit in a square-zero quotient.",
        H("Read a reflection unit in a square-zero quotient"),
        Blocks(
            Describe.Lean(DescribeId.Create("reflection-unit-readout"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionWildJet.reflection_unit_readout"),
                H("A powered-jet identity and augmentation minus one yield the signed first unit jet"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let π²=0 in a commutative ring. In the quotient assume all listed rotations f(i) equal the original unit w, the integral coefficient sum is −1, and the product of rotated powers equals (1+cπ)^k as a unit with k an integer. Then w−1=−k cπ. The product collapses to w⁻¹ and square-zero jet powers are linear for every integer exponent. In the arithmetic application the quotient is the local ring modulo the square of its maximal ideal, and rotation agreement and the powered-jet identity must be derived with the Hilbert–90 orientation fixed. The coefficient in the first maximal-ideal quotient must then be identified with the valuation reading."))), DescribeRole.Theorem))));
}
