using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class TreeEdgeReachabilityRefutationDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "TreeEdgeReachabilityRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational image of a bounded count box has integer edge states missed by all integer counts.",
        H("Integer Holes in the Edge States of a Minimal Rectangle Cover"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("edge-state-saturation-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("Saturation by some tree at a positive capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the rectangle with every left margin one, right margins (2, 2, 3, 3, 4), "
                    + "and coarse distance ten. With axes numbered from zero, the rows are 023, 123, "
                    + "014, 24 and 34. A row value sums its axis counts after complementing the counts on axes outside the root row. The claim says "
                    + "that if these rows form a minimal feasible inclusion cover and separate the axis membership patterns, then some rooted "
                    + "tree on the rows and positive common integer capacity saturate the edge "
                    + "lattice. Saturation requires an integer preimage in the same count box for "
                    + "every integer parent-minus-child edge vector with a rational preimage."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-state-saturation-refuted"),
                DeclarationHandle.Create(Module + ".result"),
                H("Every tree has an edge-state hole at every positive capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The finite cover check establishes threshold feasibility, coverage "
                        + "and inclusion minimality. Each axis has a distinct membership pattern, so every group is a singleton. For common capacity q at least one, in the unreflected counts, assign "
                        + "q minus one half to axes 0, 1 and 4, and zero to axes 2 and 3. The row values "
                        + "coincide except on row 014, where the value is higher by 2q minus one. "
                        + "Complementing the witness outside the root gives the same differences in the oriented coordinates. All differences are integers for every numbering and parent-before-child tree.")),
                    Paragraph(Text(
                        "Any integer preimage would have row values differing from those of the "
                        + "witness by one common constant. Writing a for its counts gives "
                        + "a0 = a1, a2 = a3, a4 = a0 + a2, and a2 = 2a0 + 1 minus 2q. "
                        + "The bounds and integrality force a0 = q, a2 = 1, and a4 = q + 1, "
                        + "which exceeds the capacity.")),
                    Paragraph(Text(
                        "In the fill evaluator, q is the integer part of half the radius. "
                        + "Reversing a column replaces the corresponding count by its complement in "
                        + "the box and adds an integer translation to the edge vector. This "
                        + "preserves holes. These conclusions concern attainable edge states. "
                        + "An error in the optimal full tick requires a separate comparison."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "TreeGroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
