using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9TwoMixedPureCircuitDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distance-four geometry and code shortening force a pure transverse codeword at high occupancy.",
        H("Pure support in the thirteen-pure branch"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-rank-one-bank-capacity"),
                DeclarationHandle.Create(Directory + "Q9RankOneBankCapacity.chosen_capacity_of_rank_one"),
                H("Rank-one fields give a joint chosen occupancy bound of one hundred"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With a common occupied bank and one-dimensional shortened codes, each colour has one support on the pivot transverse parity and its signed free twist on the other parity. Distance four bounds the two pivot supports by six sites in total.")),
                    Paragraph(Text("A singleton twists to five neighbours, and the opposite support twists into the distance-three and distance-five layers of the singleton. If both pivot supports have at least two sites, each has two sites at distance two and its one-flip neighbourhood has size eight. In both cases the twisted supports use at most sixteen sites in total. Six banks per colour on the pivot parity and four on the other give the bound one hundred."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-two-mixed-pure-circuit"),
                DeclarationHandle.Create(Directory + "Q9TwoMixedPureCircuit.pure_circuit_of_two_mixed"),
                H("Two mixed banks at occupancy 129 force a pure transverse codeword"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If both pure shortenings vanish, restriction to the two mixed banks is injective for each colour. The two nonzero restrictions are orthogonal under the transverse parity pairing and therefore have dimension one. Both full shortenings then have dimension one. Self-duality bounds each colour support by nine banks.")),
                    Paragraph(Text("The two mixed banks share a transverse parity. The opposite parity therefore has at most eight occupied banks counted across both colours. A singleton pivot bounds its colour by five sites per opposite-parity bank, while the other colour has at most eleven. If both pivot supports have two sites, the weighted count is at most 120. Thus one colour has a nonzero transverse codeword supported wholly on its pure banks. This is a constraint on the five-free-axis candidate of Hong, Wu and Xia's Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-thirteen-pure-circuit"),
                DeclarationHandle.Create(Directory + "Q9ThirteenPureCircuit.pure_circuit_of_thirteen_pure"),
                H("Thirteen pure banks at occupancy 129 force a pure transverse circuit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Thirteen pure banks leave at most three mixed banks. A single mixed bank violates orthogonality. With zero mixed banks, every nonzero column of an occupied colour already lies on its pure support. With two mixed banks, the preceding pure-codeword argument bounds occupancy by 120 under vanishing of both pure shortenings.")),
                    Paragraph(Text("Three mixed banks give full transverse coverage and the same transverse parity. The restrictions of the two shortened codes to the mixed banks form a line and its orthogonal plane. If both pure shortenings vanish, the mixed restriction determines every column. A parity-normalized column indexed by a free word outside that colour's union of mixed sites must vanish. The raw banks on the common parity use only the union of mixed sites. The raw banks on the opposite parity use only its one-flip neighbourhood. The line colour has the same support at all mixed banks, giving distance four between the two unions of mixed supports. The neighbourhood bounds then give at most 120 chosen points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-free-twist-locality"),
                DeclarationHandle.Create(Directory + "Q9FreeTwistLocality.weighted_row_eq_outside"),
                H("The signed free twist localizes changes in compressed columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Agreement of compressed fields outside a set of free words gives the same weighted signed row wherever the row reads only agreeing sites. On the reference transverse parity this requires all one-flip sites to lie outside the exceptional set. On the opposite parity it requires all two-flip sites to lie outside it, including the unchanged site obtained by flipping the same coordinate twice.")),
                    Paragraph(Text("The comparison holds after the same scalar readout on both fields. Applying the centred ternary lift therefore preserves the row equality without assuming that the lift respects addition. A quotient perturbation affects a pure-codeword defect only within the indicated neighbourhood."))),
                DescribeRole.Theorem)),
        []));
}
