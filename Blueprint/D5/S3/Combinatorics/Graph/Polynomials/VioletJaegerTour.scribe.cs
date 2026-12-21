using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class VioletJaegerTourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.Ribbon.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each incidence has a dart at each endpoint. A ribbon rotation is cyclic on each vertex star. At a retained incidence the tour crosses to the opposite dart before rotating. At an omitted incidence it rotates at the current vertex.",
        H("Ribbon tours and the first differing decision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("forest-cycles"),
                DeclarationHandle.Create(Prefix + "sameCycle_iff_reachable"),
                H("Forest tour cycles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite incidence set with distinct endpoint pairs, the tour darts are in the same permutation cycle exactly when their tails are connected in the retained forest. Adding a forest edge exchanges the successors of its opposite darts and joins their two cycles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tree-cycle"),
                DeclarationHandle.Create(Prefix + "tour_isCycleOn_univ_of_isTree"),
                H("The spanning-tree tour"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the retained graph is a spanning tree, all darts of the ambient incidence graph belong to one tour cycle."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("violet-divergence"),
                DeclarationHandle.Create(Prefix + "violet_first_divergence"),
                H("The first different successor is at a violet dart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two distinct retained sets with violet Jaeger tours from the same base agree through the first dart where one keeps the incidence and the other skips it, provided the first tour visits every dart. This dart is violet because an earlier reading at the opposite end would already have distinguished the tours."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("label-prefix"),
                DeclarationHandle.Create(Prefix + "firstLabelOrder_prefix"),
                H("The common first-label prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The label at either dart of an incidence is its emerald endpoint. When both tours encounter every label, agreement through a given dart gives the same first-occurrence times up to that dart. The label at the dart itself belongs to the common initial segment."))),
                DescribeRole.Theorem)),
        []));
}
