using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless;

internal sealed class LeaflessIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every connected finite simple leafless bicyclic graph of order n at least ten, Goodman–Kruskal gamma for degree and betweenness is at least (10 minus n) divided by (n minus 2). Equality holds exactly for graphs isomorphic to the triangle dumbbell, which attains the bound at every such order.",
        H("Leafless bicyclic graphs and the triangle dumbbell"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Leafless/LeaflessComposition.gamma_leafless_bicyclic"),
                H("Leafless sharp bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The degree sum leaves two units of excess above degree two. There is either one degree-four vertex or a pair of degree-three vertices. In the latter case the graph decomposes into two cycles joined by a path or three internally disjoint paths between the branch vertices.")),
                    Paragraph(Text("Geodesic score comparisons yield bounds on the concordant and discordant counts in each case. The two-cycle case attains equality precisely when both end cycles are triangles."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Leafless/LeaflessWitness.canonicalBarbell_attains"),
                H("Canonical attainment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For every order n at least ten, the canonical graph consists of two triangles joined by a path. It is connected and leafless, has n plus one edges, and its gamma is (10 minus n) divided by (n minus 2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Leafless/LeaflessIsomorphism.gamma_leafless_bicyclic_eq_iff_iso"),
                H("Equality up to isomorphism"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Under the leafless connectivity, size and order hypotheses, equality in the bound is equivalent to the existence of an isomorphism onto the canonical triangle dumbbell."))),
                DescribeRole.Theorem))));
}
