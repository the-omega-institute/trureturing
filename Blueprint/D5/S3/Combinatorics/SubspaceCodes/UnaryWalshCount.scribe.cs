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
                DescribeRole.Theorem),
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) supplied the unary one-readout method and the original Lean proofs. " +
                "The original submission credits the research agent for the written marked-shell construction and the preceding three-value reduction. " +
                "[Original submission](https://github.com/the-omega-institute/trureturing/pull/39825) and " +
                "[original Lean source](https://github.com/the-omega-institute/trureturing/blob/7dc6c7efa882043644bc6e87195225ff77cf7238/D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.lean).")),
            Paragraph(Text("For natural k put r = k+1. For r unit signs with b true entries, adding r−1 to the sign sum gives the shifted tail R = 2b−1, ranging from −1 to 2r−1. " +
                "Only the all-minus assignment has a negative tail, so replacing the signed sum by the absolute sum adds two. " +
                "Sign reversal cancels the unshifted unit signs, giving Σ|R| = 2ʳ(r−1)+2. For a nonzero integer x, |R| < 2r ≤ |2rx|, so the two absolute values |2rx+R| and |2rx−R| sum to 4r|x|. At x=0 they sum to 2|R|. " +
                "Consequently the complete tail readout is 4[2ᵏ·2(k+1)|x| + 1_{x=0}(2ᵏk+1)]. For a finite integer-valued family f and integer target t, sum these readouts at x = f(i)−t over the entire domain. Division by four and reduction modulo 2ᵏ give the cardinality of the fiber of t when the domain has fewer than 2ᵏ elements. " +
                "If the family admits a bijection reversing the statistic's sign, an independent target selector at weight 2(k+1)|t| gives the two shifts f(i)+|t| and f(i)−|t|. Reindexing by the bijection and using evenness of the tail readout gives equal sums at these shifts, including t=0. " +
                "Dividing their aggregate by eight and reducing modulo 2ᵏ recovers the same multiplicity under the strict entire-domain cardinality bound. The power of two arises from the complete sign sum with unit tail weights. " +
                "[Historical arithmetic](https://github.com/the-omega-institute/trureturing/blob/7dc6c7efa882043644bc6e87195225ff77cf7238/D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.lean#L38-L192).")),
            Paragraph(Text("In the original marked-shell application, E is the available graph edge count, j is the selected edge count (j≤E), and m is the number of vertices on each side of the square bipartite graph. " +
                "The intended flag assignment in the historical marked construction labels the odd-degree sector by (a=true,b=false), with Boolean flags a,b. " +
                "Its selector weights are E+1 and E+(E+1)+m+1. The exact equality j+(if a then E+1 else 0)+(if b then E+(E+1)+m+1 else 0)=E+1+m holds exactly when j=m, a is true and b is false. " +
                "If b is true its weight alone exceeds the target by E+1. If both flags are false, j≤E is strictly below the target. With b false and a true, cancelling E+1 leaves precisely j=m, including the converse. " +
                "Under this intended sector encoding, the two selector weights isolate the target m-edge odd-degree shell from the even-degree and complemented sectors. Establishing the physical CFC/graph encoding of those flags remains a separate requirement beyond the arithmetic identity. The odd-degree m-edge subsets have degree one at each vertex on either side because m positive degrees sum to m. Conversely, a perfect matching has degree one at each vertex and therefore has m edges and odd degrees. " +
                "The present matching theorem counts this fiber directly with the restricted-family cardinality bound. " +
                "[Original selector identity](https://github.com/the-omega-institute/trureturing/blob/7dc6c7efa882043644bc6e87195225ff77cf7238/D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.lean#L194-L200).")),
            Paragraph(Text("Zhang reports replaying 530 square bipartite graphs through side size three against direct permutation counts. " +
                "The original compact phase-Bell CFC representation and permanent reduction are written applications. The exact finite integer results require the stipulated complete aggregates and strict cardinality bounds. The physical and oracle correspondence, precision and resource requirements, expanded matrix-oracle complexity, approximation and optional-discard hardness remain open here. " +
                "Faithful source-owner Reg enrollment, the mirror and checked binding evidence remain outstanding. " +
                "[Original replay and scope](https://github.com/the-omega-institute/trureturing/pull/39825), " +
                "[phase-Bell motivation](https://github.com/the-omega-institute/trureturing-books/blob/922710c051722190bc2a6c31150f900aed569464/books/quantum-geometry/zh/ch13-s02-bell-states.md) and " +
                "[source-owner registration](https://github.com/the-omega-institute/trureturing/issues/39824).")))));
}
