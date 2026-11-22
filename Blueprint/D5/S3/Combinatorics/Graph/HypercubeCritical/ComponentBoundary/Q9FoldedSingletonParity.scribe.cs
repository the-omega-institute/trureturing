using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary;

internal sealed class Q9FoldedSingletonParityDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9FoldedSingletonParity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The binary closed-neighbourhood equations force an even number of neighbouring singleton fibres along every fold.",
        H("Singleton parity under a coordinate fold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-fold-sum"),
                DeclarationHandle.Create(Module + ".foldedNeighborSum_eq_zero"),
                H("The folded binary word has zero transverse neighbour sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let f be a binary word on the nine-cube with zero closed-neighbourhood sum at every vertex. Choose any fold axis a. On each two-point fibre write s for the sum in the field with two elements of its endpoint values of f. At every vertex x, the sum of s over the eight neighbours along axes other than a is zero.")),
                    Paragraph(Text("At either endpoint of the fibre of x, split off the contribution of axis a. The remaining neighbour sum equals the sum of the two endpoint values. Add the two equalities. On the right, the endpoint sum occurs twice and cancels. On the left, the transverse flips commute with the fold flip, so the terms pair into the eight neighbouring fibre sums."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balanced-cubic-singleton-parity"),
                DeclarationHandle.Create(Module + ".even_singletonNeighborCount"),
                H("Balanced cubic supports have even singleton neighbour count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let S induce a 3-regular subgraph of the nine-cube and admit a switching function for Huang's signed cube matrix on S. For every fold axis and every centre vertex, an even number of the eight transverse neighbouring fibres contain exactly one point of S.")),
                    Paragraph(Text("At a vertex of S there are three occupied neighbours, so adding the vertex itself gives binary sum zero. At an exterior vertex the balance equations give an even number of occupied neighbours. Thus the indicator of S satisfies the binary closed-neighbourhood equation throughout the cube. The sum of the two endpoint bits equals one exactly on a singleton fibre. The binary fold identity gives the claimed parity."))),
                DescribeRole.Theorem),
            Paragraph(Text("In the equal-shadow search, a row with selected contacts of both signs must have an empty fibre. A row with selected contacts of one sign must have a singleton fibre if it stays uniform. These implications use the signed-shadow realization conditions. If the remaining candidate mask contains no column with an opposite-sign contact at a uniform row, every completion using that mask leaves the row uniform.")),
            Paragraph(Text("The known-row mask is the union of the mixed rows and the uniform rows forced in this way. At a centre whose eight transverse neighbours lie in that mask, the singleton bits are fixed by the forced uniform rows. An odd count of these rows contradicts the theorem for every balanced cubic completion using the candidate mask. This test uses only the local occupancy and the allowed contacts.")),
            Paragraph(Text("Hong, Wu and Xia's Problem 2 includes deciding whether f₂(Q₉) equals 3 or 4, where f₂ minimizes the induced maximum degree on sets of size α(Q₉) + 2. The parity theorem excludes completions satisfying the stated local mask condition. The value of f₂(Q₉) remains open here. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
        []));
}
