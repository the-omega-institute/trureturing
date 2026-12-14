using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class GroupedTracesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two pair-avoiding classes with disjoint grouped traces need at least 34 points.",
        H("Counting grouped traces"),
        Blocks(
            Describe.Lean(DescribeId.Create("grouped-traces-bound"),
                DeclarationHandle.Create(Prefix + "grouped_traces_bound"),
                H("Seventeen points per class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Pick one point from each of two distinct groups and a member avoiding both points. "
                    + "Its trace uses at least eight points in some group. One of the original groups "
                    + "is disjoint from that group and contributes eight more. The chosen point from "
                    + "the other original group lies outside both counted sets. Adding the bounds for "
                    + "two disjoint pools rules out a total of 32 points. The application to Research 23 "
                    + "assumes the group structure and trace bounds."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
