using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class ReciprocalFloorAdjacencyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ReciprocalFloorAdjacency", H("Reciprocal floor radial support and adjacency"), Blocks(
            Describe.Lean(DescribeId.Create("reciprocal-radial-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency.reciprocal_radial_bound"),
                H("Radial support from reciprocal floor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact reciprocal opposite floor inequality implies that every feature dot is bounded by the original squared norm."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reciprocal-floor-cone-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency.reciprocal_floor_cone_impossible"),
                H("Reciprocal floor cone exclusion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two literal reciprocal dot floor bounds exclude a positive conic intermediate between floor-related rays in orthogonal coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordered-route-floor-identity"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency.ordered_route_floor_identity"),
                H("Ordered route inner floor identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For actual imported literal priced route triangles, either inner coefficient at the floor forces the outer coefficient equal to the other inner coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordered-outer-floor-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency.ordered_outer_floor_iff"),
                H("Ordered outer floor equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual ordered outer coefficient is at the common floor exactly when both inner coefficients are at the floor. The planar adjacency and exhaustive class-minimum certificate remain written mathematics."))), DescribeRole.Theorem))));
}
