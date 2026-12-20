using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class UnaryWalshCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unary-weight signed readout decodes level counts and counts perfect matchings over the odd-degree shell of a finite bipartite graph.",
        H("Unary-weight Walsh count readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("unary-single-readout-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count"),
                H("Decode a target multiplicity from one weighted sign readout"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed statistic on the finite input domain admits a sign-reversing bijection. After adding the independent target selector and the shifted unit-sign tail, divide the aggregate by eight and take its residue modulo two to the power k. When the input domain has strictly fewer elements than that modulus, the residue is the exact target multiplicity. The proof applies the integral endpoint identity from CycleWalsh to the unit-sign tail."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unary-readout-bipartite-matchings"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unaryReadout_bipartite_matchings"),
                H("Count perfect matchings by reading out the edge count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restrict the finite sum to subsets of the graph edges with odd degree at every vertex on both sides. With m vertices on each side, the subsets of size m are precisely the perfect matchings by the CycleWalsh degree sum on each side. Divide the unary aggregate over the restricted domain by four and take its residue modulo two to the power k. The residue equals the matching count when the restricted domain has cardinality strictly below the modulus."))),
                DescribeRole.Theorem))));
}
