using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class ConeTraceColourDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative colouring across two cones",
        H("Relative colouring across two cones"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shared-vertex-traces-give-relative-colour-fences"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ConeTraceColour.categorical_colour_of_cone_trace"),
                H("Peeling a colour into its receiving cone"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Keep faces in the receiving cone fixed. Raise each remaining face to the departing cone's apex and then restrict it to the shared vertices together with that apex. The resulting order fence permits each colour to use its own receiving cone and fixes its prescribed simplex trace. In the Library application to two squares sharing a ridge, the cycle containing the entering facet determines which two-cycle pair to cut off. The resulting three-facet interface has few enough prescribed vertices for the two receiving cones to accommodate every seed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("missing-trace-obstructs-a-fixed-receiving-map"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ConeTraceColour.no_fixed_receiving_map_of_missing_trace"),
                H("A missing monochromatic trace obstructs a fixed peel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("All singleton faces of the missing trace are fixed. Monotonicity forces the endpoint of the trace to contain their union. The Library exhibits this obstruction in a triangulated PL four-ball with a single dual block of rank six."))),
                DescribeRole.Theorem))));
}
