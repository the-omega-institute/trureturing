using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PStability;

internal sealed class OriginalEndpointDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every proposed polynomial has infinitely many graphic exceptions in some P-stable family.",
        H("The arbitrary-family clause of Conjecture 6.1"),
        Blocks(
            Paragraph(Text("The carrier is the set of nonincreasing finite natural degree vectors with even sum. The downward ratio is Equation (1) of Erd\u0151s, Mikl\u00f3s and Soukup (arXiv:2405.12013v2). Relabeling a padded half-graph to sorted labels puts the exact upward identity and the finite Appendix bounds on the same sequence.")),
            Describe.Lean(
                DescribeId.Create("realization-relabel"), DeclarationHandle.Create(Owner + "realizationRelabel"),
                H("Transport of realization fibers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A bijection of vertex labels sends each realization to a graph with the relabeled natural degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("perturbed-relabel"), DeclarationHandle.Create(Owner + "perturbedRelabel"),
                H("Transport of signed perturbations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same bijection transports the distinct labels witnessing the two signed changes and preserves the entire perturbed fiber."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decrease"), DeclarationHandle.Create(Owner + "decrease"),
                H("The two-coordinate decrease"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract one at each of two chosen coordinates in the integer degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("paper-down"), DeclarationHandle.Create(Owner + "paperDown"),
                H("The downward ratio in Equation (1)"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the realization counts of the decreased vectors over increasing index pairs and divide by the base count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("down-ratio-eq-paper-down"), DeclarationHandle.Create(Owner + "downRatio_eq_paperDown"),
                H("Agreement with Equation (1)"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing index pairs represent unordered distinct pairs on the sorted labels. The downward fibers have the same counts in both expressions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("degree-sequence"), DeclarationHandle.Create(Owner + "DegreeSequence"),
                H("Sorted even-sum vectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The carrier records a length and a nonincreasing natural vector whose sum is even."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("length"), DeclarationHandle.Create(Owner + "length"),
                H("Sequence length"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read the length from the carrier."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("degrees"), DeclarationHandle.Create(Owner + "degrees"),
                H("The degree vector"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read the natural degree at each finite index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("is-graphic"), DeclarationHandle.Create(Owner + "IsGraphic"),
                H("Graphic sequences"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Require a simple graph with the specified labeled degrees."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-sequence"), DeclarationHandle.Create(Owner + "GraphicSequence"),
                H("The graphic subtype"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep precisely the sequences with an inhabited realization fiber."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-length"), DeclarationHandle.Create(Owner + "graphicLength"),
                H("Length on the graphic subtype"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read the length of the underlying sequence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-up"), DeclarationHandle.Create(Owner + "graphicUp"),
                H("Upward ratio on graphic sequences"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate the upward ratio on the underlying degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-down"), DeclarationHandle.Create(Owner + "graphicDown"),
                H("Downward ratio on graphic sequences"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate the downward ratio on the underlying degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-mixed"), DeclarationHandle.Create(Owner + "graphicMixed"),
                H("Mixed ratio on graphic sequences"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate the mixed ratio on the underlying degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("partial-ratio"), DeclarationHandle.Create(Owner + "partialRatio"),
                H("Paper ratio on the full carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use Equation (1) on the underlying degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic-degree-bound"), DeclarationHandle.Create(Owner + "graphic_degree_bound"),
                H("Degree bound for graphic sequences"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vertex in a graph realizing the sequence has degree strictly less than the length."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("graphic-denominator-pos"), DeclarationHandle.Create(Owner + "graphic_denominator_pos"),
                H("Positive denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Graphicness supplies a member of the finite realization fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sorted-labels"), DeclarationHandle.Create(Owner + "sortedLabels"),
                H("Sorting by relabeling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an equivalence from the finite index type that orders the given degrees."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sorted-labels-antitone"), DeclarationHandle.Create(Owner + "sortedLabels_antitone"),
                H("Nonincreasing degrees after sorting"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The chosen equivalence lists the degrees in descending order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("to-graphic-sequence"), DeclarationHandle.Create(Owner + "toGraphicSequence"),
                H("A sorted graphic sequence from a labeled graph fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sort the degrees, transport a realization to the new labels, and use the degree-sum identity for parity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("padded-sequence"), DeclarationHandle.Create(Owner + "paddedSequence"),
                H("Sorted padded half-graph sequence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the prescribed number of new universal labels and sort the resulting degree vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("half-graph-padding"), DeclarationHandle.Create(Owner + "halfGraphPadding"),
                H("Realization of the padding hypotheses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sorted padded half-graphs have the required length, upward identity, exponential source bound and normalized Appendix comparisons."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("paper-p-stable"), DeclarationHandle.Create(Owner + "PaperPStable"),
                H("P-stability on the paper carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One polynomial bounds Equation (1) for every graphic member of the family. The family may also contain nongraphic members."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("paper-universal-bound"), DeclarationHandle.Create(Owner + "PaperUniversalBound"),
                H("The unrestricted conjectured polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One polynomial is required to have a finite set of graphic violations in each P-stable family."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("paper-family-above-degree"), DeclarationHandle.Create(Owner + "paper_family_above_degree"),
                H("A graphic P-stable family for each degree bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every member is graphic and the lengths are unbounded. Every polynomial of degree at most the specified bound is exceeded by every sufficiently long member of that family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paper-infinitely-many-violations"), DeclarationHandle.Create(Owner + "paper_infinitely_many_violations"),
                H("Infinitely many graphic violations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a given polynomial, select the family for its degree. A finite violating set would have bounded lengths, contradicting eventual violation at unbounded lengths."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paper-no-universal-polynomial"), DeclarationHandle.Create(Owner + "paper_no_universal_polynomial"),
                H("Refutation of the arbitrary-family clause"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proposed universal polynomial fails on infinitely many graphic sequences in the family chosen for its degree. The separate simple-region clause remains open."))),
                DescribeRole.Theorem))));
}
