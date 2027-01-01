using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.CuspPacking;
internal sealed class HoffmanPurcellDecoratedTriangleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Hyperideal/CuspPacking/HoffmanPurcellDecoratedTriangle.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "HoffmanPurcellDecoratedTriangle", H("Exact local decorated ideal triangle geometry"), Blocks(
            Paragraph(Text("The actual protected Lorentz horoball interface supplies closed-pair disjointness. This module gives the sector and shared-edge product identity, exact strict local pair separation and opposite-edge avoidance for the literal ideal triangle with vertices infinity, zero and one. The global complete-surface gluing and topological realization are proved separately in the audited written result.")),
            Describe.Lean(DescribeId.Create("sector"), DeclarationHandle.Create(Prefix + "sector"),
                H("Literal ideal-triangle horocyclic sector value"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal ideal-triangle horocyclic sector value."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sector-pos"), DeclarationHandle.Create(Prefix + "sector_pos"),
                H("Corner value positivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Corner value positivity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shared-edge-product"), DeclarationHandle.Create(Prefix + "shared_edge_product"),
                H("Shared edge product as squared shrink-to-length ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Shared edge product as squared shrink-to-length ratio."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("adjacent-product-eq"), DeclarationHandle.Create(Prefix + "adjacent_product_eq"),
                H("Equal shared-edge products on neighboring decorated triangles"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal shared-edge products on neighboring decorated triangles."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-edge-product"), DeclarationHandle.Create(Prefix + "strict_edge_product"),
                H("Common shrinking yields strict pairwise separation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Common shrinking yields strict pairwise separation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("triangle-pairwise-disjoint"), DeclarationHandle.Create(Prefix + "triangle_pairwise_disjoint"),
                H("All three literal Lorentz horoballs are strictly disjoint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All three literal Lorentz horoballs are strictly disjoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("infinity-avoids-opposite-side"), DeclarationHandle.Create(Prefix + "infinity_avoids_opposite_side"),
                H("Infinity horoball avoids opposite unit semicircle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Infinity horoball avoids opposite unit semicircle."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-avoids-opposite-side"), DeclarationHandle.Create(Prefix + "zero_avoids_opposite_side"),
                H("Zero horoball avoids opposite vertical side"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero horoball avoids opposite vertical side."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-avoids-opposite-side"), DeclarationHandle.Create(Prefix + "one_avoids_opposite_side"),
                H("Unit horoball avoids opposite vertical side"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unit horoball avoids opposite vertical side."))), DescribeRole.Theorem)
        )));
}
