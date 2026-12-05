using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class FiniteReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded multipartite cases.", H("The bounded multipartite cases"), Blocks(
            Describe.Lean(DescribeId.Create("star-finite-reduction-1"),
                DeclarationHandle.Create(Prefix + "exists_sorted_multipartite_model"),
                H("Sorting multipartite classes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite complete multipartite graph is isomorphic to one with a finite ordinal in each nonadjacency class and the classes arranged in decreasing order of size. The isomorphism preserves degrees and the adjacent degree-sum condition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-finite-reduction-2"),
                DeclarationHandle.Create(Prefix + "bounded_decomposition"),
                H("Decomposition within the finite bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the bounded range, a sorted positive part list either has a threshold-preserving vertex deletion or has a checked score certificate. Extend a decomposition after deletion by using the allowed degree of the deleted vertex, or turn the certified scores into an orientation by Hall."))),
                DescribeRole.Theorem))));
}
