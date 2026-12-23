using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven;

internal sealed class MaSevenSevenCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The seven-coordinate collision bound.",
        H("The seven-coordinate collision bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-large7"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/SevenCollision.arrange_large7"),
                H("arrange_large7"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct unit coordinates at a modulus at least 49 coprime to 210, doubling paths and short-period constraints bound the joint multiplier count. The total collision weight is at most 41, strictly below 42."))),
                DescribeRole.Theorem))));
}
