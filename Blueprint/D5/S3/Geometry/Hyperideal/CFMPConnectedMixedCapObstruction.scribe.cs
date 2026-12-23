using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal;
internal sealed class CFMPConnectedMixedCapObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected CFMP carrier with a strict mixed-cap ledger",
        H("Connected CFMP carrier with a strict mixed-cap ledger"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-cap-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPConnectedMixedCapObstruction.upperBadTotals"),
                H("Connected CFMP carrier with a strict mixed-cap ledger"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a literal connected oriented 160-tetrahedron pairing, 25 exact mixed-cap lower scores pass. Two designated owner patterns provide the rational bad-corner tests for the written uniform-certificate obstruction. The continuous uniform-cap inequality and general geometric realization are not asserted by this finite theorem."))),
                DescribeRole.Theorem))));
}
