using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TenSetSurplusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenSetSurplus.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three units of surplus force a total cost of at least seven.",
        H("A ten-set with an outside common miss"),
        Blocks(
            Describe.Lean(DescribeId.Create("ten-set-surplus"),
                DeclarationHandle.Create(Prefix + "ten_set_surplus"),
                H("Concentrating the replication deficits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If total cost is at most six, the covered-pair bound forces both endpoints "
                    + "to have positive deficits from ten and consume at least three units together. "
                    + "This exhausts the deficit budget. Only that pair can be covered, "
                    + "so linearity limits the intersection surplus to one."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus"))]));
}
