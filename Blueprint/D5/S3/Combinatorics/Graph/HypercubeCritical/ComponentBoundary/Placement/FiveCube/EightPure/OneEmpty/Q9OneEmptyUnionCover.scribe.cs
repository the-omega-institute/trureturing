using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty;

internal sealed class Q9OneEmptyUnionCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight pure chosen fibres with one empty chosen fibre reduce to fifteen uncoloured layouts.",
        H("An orbit reduction with one empty chosen fibre"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-one-empty-uncoloured-reduction"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover.exists_remaining_layout"),
                H("Fifteen uncoloured layouts remain"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("This reduction concerns the 258-vertex branch of Hong, Wu and Xia’s Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
                    Paragraph(Text("Translations and coordinate permutations act jointly on the eight pure masks and the empty mask. The same permutation acts on the transverse incidence directions. The uncoloured population, degree and capacity rows eliminate every orbit outside the fifteen listed layouts."))),
                DescribeRole.Theorem)),
        []));
}
