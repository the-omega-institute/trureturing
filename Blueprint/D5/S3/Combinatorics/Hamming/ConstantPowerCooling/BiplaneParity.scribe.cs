using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class BiplaneParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd rectangle certificates on five biplane supports.",
        H("Obstructions to signing"),
        Blocks(
            Describe.Lean(DescribeId.Create("five-obstructions"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneParity.five_obstructions"),
                H("Five inconsistent systems of rectangle equations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Encode each negative sign by one in the field of two elements. "
                    + "The four corners of each supported rectangle must sum to one. "
                    + "The five lists contain 15, 9, 9, 9 and 11 rectangles respectively. "
                    + "Sorting the corners pairs equal cells, so their sum is zero, "
                    + "contradicting the odd number of equations. This verifies the "
                    + "five explicit masks independently of the external classification."))),
                DescribeRole.Theorem)),
        []));
}
