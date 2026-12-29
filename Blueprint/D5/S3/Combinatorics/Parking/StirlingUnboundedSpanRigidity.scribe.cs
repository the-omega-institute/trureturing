using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingUnboundedSpanRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingUnboundedSpanRigidity", H("Unbounded local position span for literal Stirling fibres"), Blocks(
            Paragraph(Text("The exact two-word fibre has no crossing natural move and cannot be connected by any substitution changing fewer than four-m positions, even noncontiguously. At every cap there is an explicit actual order-three-m fibre defeating it.")),
            Describe.Lean(DescribeId.Create("no-natural-cross"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.no_natural_cross"),
                H("Exact bidirectional natural move cross-edge exclusion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact bidirectional natural move cross-edge exclusion for the actual Stirling displacement fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("span-edge-rigid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.span_edge_rigid"),
                H("All capped-position fibre edges are loops"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All capped-position fibre edges are loops for the actual Stirling displacement fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("span-path-rigid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.span_path_rigid"),
                H("All finite capped-position fibre paths are constant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All finite capped-position fibre paths are constant for the actual Stirling displacement fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("span-move-edge"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.span_move_edge"),
                H("Contiguous capped substitutions lie in position-cap graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Contiguous capped substitutions lie in position-cap graph for the actual Stirling displacement fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("every-span-cap-disconnected"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.every_span_cap_disconnected"),
                H("Exact all-order bounded-position disconnection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact all-order bounded-position disconnection for the actual Stirling displacement fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-uniform-span-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity.no_uniform_span_cap"),
                H("No uniform span cap connects all actual fibres"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No uniform span cap connects all actual fibres for the actual Stirling displacement fibre."))), DescribeRole.Theorem)
        )));
}
