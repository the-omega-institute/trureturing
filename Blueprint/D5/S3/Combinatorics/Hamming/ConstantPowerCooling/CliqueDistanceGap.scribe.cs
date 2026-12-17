using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CliqueDistanceGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two ten-cliques in the complement of a maximal packing cannot meet in three through seven points under the excess bound.",
        H("Distances between uncovered ten-sets"),
        Blocks(
            Describe.Lean(DescribeId.Create("distance-gap"),
                DeclarationHandle.Create(Prefix + "packing_ten_clique_distance_gap"),
                H("Forbidden intersection sizes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take two ten-sets whose internal pairs are uncovered by an inclusion-maximal linear "
                    + "packing of eleven-sets on 112 points. Assume their union has total excess at most "
                    + "fourteen. The common part has a cost lower bound from its two smallest excesses. "
                    + "Each point of one difference must form a covered pair with some point of the other. "
                    + "The covered common-miss bound then charges the opposite difference for each light "
                    + "point. Combining the two estimates gives the distance restriction of Research 23 "
                    + "without specifying the size of the shadow support."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses"))]));
}
