using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class BiplaneDeletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rectangle obstructions after eight row deletions.",
        H("Deleting rows of the five biplane supports"),
        Blocks(
            Describe.Lean(DescribeId.Create("eight-deletions"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion.eight_deletions"),
                H("At least one parity obstruction survives"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each support take a list of seventeen odd rectangle certificates, "
                    + "allowing repetition. Each used cell pairs with another occurrence "
                    + "in its certificate, so a signing must delete a row of each certificate. "
                    + "Each row hits at most two entries of the list. Eight deletions "
                    + "can therefore hit at most sixteen entries."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneParity"))]));
}
