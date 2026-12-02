using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class MarkedNerveGraphAbsorptionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/MarkedNerveGraphAbsorption";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable categorical covers from finite order factors",
        H("Stable categorical covers from finite order factors"),
        Blocks(
            Theorem("order-factors-category", "hasCategoricalCover_of_order_factors",
                "Two order factors give a stable categorical two-cover",
                "In a finite complex with contractible realization, fence each Boolean colour "
                + "inclusion through a finite poset with a properly two-coloured order complex. "
                + "The fences induce contiguity factorizations through the two graph "
                + "parameters. The tetrahedral refinement adds parameter subdivisions faster "
                + "than ambient subdivisions, allowing the two nullhomotopies to contract "
                + "the regions at a common ambient depth."),
            Theorem("height-two-order-factors-category", "hasCategoricalCover_of_height_two_factors",
                "Height-two parameters give a stable two-cover in a contractible realization",
                "Colour minimal elements and nonminimal elements differently. A strict "
                + "comparison has distinct colours because there is no strict triple."),
            Theorem("cofacet-nerve-graph-absorption", "hasCategoricalCover_of_nerve_graph_factor",
                "A cofacet nerve can retain graph cycles",
                "In a finite complex with contractible realization, pull back the nerve fence "
                + "by taking all marks below a face. Postcompose "
                + "with the union of the marks. The categorical avoiding region supplies "
                + "the second parameter, which is a point."),
            Theorem("ambient-mark-union-category", "hasCategoricalCover_of_mark_union_height_two",
                "The ambient mark unions can supply the graph parameter",
                "Assume a finite complex with contractible realization and a categorical avoiding "
                + "region. Taking the union of the marks below a face is pointwise below inclusion. "
                + "This map factors through the ordered range of the ambient union map. "
                + "A height-two bound on that range does not require a dimension bound "
                + "on the cofacet nerve itself."),
            Theorem("large-mark-union-rank", "mark_union_no_three_of_card",
                "Large marks exclude a strict triple of unions",
                "The first union contains a mark. Each strict inclusion raises the "
                + "cardinality, so a triple contradicts the upper ambient bound."),
            Theorem("large-marks-category", "hasCategoricalCover_of_large_marks",
                "The two largest face sizes give a stable categorical two-cover",
                "Assume a finite complex with contractible realization. The marked faces belong "
                + "to the two largest allowable face sizes "
                + "and the avoiding region is categorical. The cardinality bound gives a "
                + "height-two ambient union parameter and hence a stable two-cover."))));

    private static DocumentBlock Theorem(string id, string declaration,
        string title, string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
