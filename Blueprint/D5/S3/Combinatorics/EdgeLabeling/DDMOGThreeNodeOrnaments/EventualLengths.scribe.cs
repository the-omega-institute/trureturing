using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments;

internal sealed class EventualLengthsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When can one set of directed-cycle rows attach at all sufficiently large base orders?",
        H("Large-order rigidity and eventual three-node DDM ornament lengths"),
        Blocks(
            Paragraph(Text("The existing arithmetic row model represents the actual unshifted weighted sum of a consecutively labeled DDM base and disjoint directed cycles. Adding the base order leaves the internal predecessor-minus-successor weights unchanged. For a fixed magnitude, the signed label balance has an order coefficient equal to the signed count difference and a constant term equal to the signed offset-sum difference.")),
            Describe.Lean(DescribeId.Create("large-order-cutoff"), DeclarationHandle.Create(Prefix + "stable_of_large_order"),
                H("One large fitting base order forces row stability"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There are m = pL labeled positions, each with one-based offset at most m. Therefore both signed offset sums belong to the interval from zero to m squared. At a feasible order larger than m squared, a nonzero signed count difference cannot cancel the offset-sum difference. Opposite sign counts and unshifted offset sums must agree at every active magnitude. This cutoff is a sufficient uniform bound, not a claim of leastness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fixed-order"), DeclarationHandle.Create(Prefix + "actualAt_iff"),
                H("The fixed-order condition is actual graph attachment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing WeightedSum correspondence translates a graph attachment at specified base order into a bijective cyclic row table at the same order. Conversely, an arithmetic witness attaches to the consecutively labeled edgeless base, so the fixed-order existential graph claim has the same witnesses. It is not a surrogate independent of graph attachment."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unbounded-fixed-equivalence"), DeclarationHandle.Create(Prefix + "unbounded_iff_fixed"),
                H("Unbounded orders are equivalent to one eventually valid row table"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If some row table exists at arbitrarily large base orders, select a witness above the uniform cutoff. Its signed balances are stable, and the same rows work at every larger order. Thus the quantifiers may be exchanged without choosing an infinite sequence or using a pigeonhole argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("eventual-minimum"), DeclarationHandle.Create(Prefix + "eventual_minimum"),
                H("Exact common cycle length under both strengthened quantifiers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For at least four cycles and exactly three attachment nodes, the least length is three for multiples of four and four otherwise. Once a triangular row table works at consecutive orders, both total shifted label sums are even; their difference is three times the number of cycles, so the cycle count is even. The existing triangular parity exclusion rules out counts congruent to two modulo four. The upper bound repeats the existing four-triangle certificate and uses the existing all-order quadrilateral family. The theorem covers both arbitrarily large actual orders and a single row table valid on every sufficiently large consecutively labeled oriented DDM base. It does not change the earlier unrestricted existential classification, where order-dependent odd-count triangle examples can occur."))), DescribeRole.Theorem)
        )));
}
