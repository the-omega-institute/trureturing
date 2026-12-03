using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PStability;

internal sealed class JoinDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PStability/Join.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjoining prescribed universal vertices preserves the fixed-label upward ratio.",
        H("Universal vertices and realization fibers"),
        Blocks(
            Paragraph(Text("The padded vertex set is a disjoint sum. Every pair involving a new vertex is an edge. Restriction to the old vertices recovers a realization of the original degree vector. An upward perturbation involving a new label would force a degree above the maximum.")),
            Describe.Lean(
                DescribeId.Create("vertex-degree"), DeclarationHandle.Create(Owner + "vertexDegree"),
                H("Vertex degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count the neighbors of a vertex on the finite label type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("vertex-degree-lt-card"), DeclarationHandle.Create(Owner + "vertexDegree_lt_card"),
                H("Maximum degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Looplessness removes the vertex itself from its neighbor set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("universal-join"), DeclarationHandle.Create(Owner + "universalJoin"),
                H("Universal join"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep the old edges and connect every pair of distinct vertices that includes a new label."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("padded-degree"), DeclarationHandle.Create(Owner + "paddedDegree"),
                H("Padded degrees"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Add the number of new labels to the old degrees. Each new vertex has degree one less than the total number of labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("realization"), DeclarationHandle.Create(Owner + "Realization"),
                H("Realization fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fiber consists of simple graphs with the specified degree at every label."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graphic"), DeclarationHandle.Create(Owner + "Graphic"),
                H("Graphic vectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector is graphic when its realization fiber is inhabited."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("realization-equiv"), DeclarationHandle.Create(Owner + "realizationEquiv"),
                H("Restriction and padding"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restriction to the old labels and the universal join are inverse maps on the two fibers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("realization-count"), DeclarationHandle.Create(Owner + "realizationCount"),
                H("Realization count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count the fixed-label graphs in the fiber."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("realization-count-padded-degree"), DeclarationHandle.Create(Owner + "realizationCount_paddedDegree"),
                H("Invariance of realization counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The restriction equivalence preserves cardinality for every degree vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("realization-count-pos-iff"), DeclarationHandle.Create(Owner + "realizationCount_pos_iff"),
                H("Positive count and graphicness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite realization fiber has positive cardinality exactly when it is inhabited."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vertex-pairs"), DeclarationHandle.Create(Owner + "vertexPairs"),
                H("Unordered perturbation pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the off-diagonal unordered pairs of distinct labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("raise-pair"), DeclarationHandle.Create(Owner + "raisePair"),
                H("Upward perturbation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increase the degree by one at each label in the selected pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("upward-sum"), DeclarationHandle.Create(Owner + "upwardSum"),
                H("Total upward count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the perturbed realization counts over all unordered distinct pairs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("upward-ratio"), DeclarationHandle.Create(Owner + "upwardRatio"),
                H("Upward ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide the upward count by the realization count in the rationals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("upward-sum-padded-degree"), DeclarationHandle.Create(Owner + "upwardSum_paddedDegree"),
                H("Invariance of upward counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Old pairs contribute equally by restriction. Pairs touching a new label yield empty fibers by the maximum degree bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("upward-ratio-padded-degree"), DeclarationHandle.Create(Owner + "upwardRatio_paddedDegree"),
                H("Invariance of the upward ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a graphic vector the numerator and denominator are preserved and both base counts are positive."))),
                DescribeRole.Theorem))));
}
