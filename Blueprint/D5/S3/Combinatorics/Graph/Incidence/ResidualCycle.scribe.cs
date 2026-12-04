using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;
internal sealed class ResidualCycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual incidence after dropping an arbitrary edge block is literal contraction, and all nonempty fibres are equinumerous.",
        H("The residual cycle law of edge-block contraction"),
        Blocks(
            Describe.Lean(DescribeId.Create("component-zero-boundaries"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.componentBalance_iff_edgeSpan"),
                H("Construct the missing incidence from component roots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Route differences telescope along the dropped edges. Every vector with zero sum in each component is an explicit root-difference linear combination, giving the reverse implication without simple-graph assumptions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("contraction-residual-law"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.contraction_residual_law"),
                H("Project the zero boundary onto literal contracted endpoints"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The surviving vector lifts precisely when its incidence vanishes in the graph with contracted endpoints, keeping loops and parallel slots literal. A lift translates the dropped-edge cycle kernel onto its fibre, so finite uniform cycle data push forward uniformly. The physical Bell row and surface Pfaffian algorithm are not part of the Lean statement."))),
                DescribeRole.Theorem))));
}
