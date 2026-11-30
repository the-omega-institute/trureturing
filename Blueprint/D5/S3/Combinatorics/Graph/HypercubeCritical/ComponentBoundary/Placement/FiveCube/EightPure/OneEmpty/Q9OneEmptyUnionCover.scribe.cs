using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty;

internal sealed class Q9OneEmptyUnionCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fifteen uncoloured layouts account for the one-empty case, and each two-colour assignment violates the incidence bounds.",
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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-one-empty-colour-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover.no_one_empty"),
                H("The one-empty layouts admit no two-colour incidence profile"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose the eight pure masks split into two nonempty, disjoint colour classes and the single empty mask lies outside their union. An admissible profile records the chosen and opposite populations and the free and transverse incidence counts for each colour. Its sum satisfies the uncoloured bounds, so the same translation and coordinate permutation put the profile on one of the fifteen uncoloured layouts.")),
                    Paragraph(Text("Each layout has 254 nonempty proper subsets of its pure masks. Assigning one colour to such a subset determines the other colour on its complement. The orbit tables check that every assignment reaches a listed representative by a translation, a coordinate permutation and, when needed, a swap of colours. For each representative, a nonnegative combination of admissible incidence inequalities yields a contradiction."))),
                DescribeRole.Theorem)),
        []));
}
