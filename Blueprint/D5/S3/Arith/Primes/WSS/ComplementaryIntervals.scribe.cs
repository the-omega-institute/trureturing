using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes.WSS;

internal sealed class ComplementaryIntervalsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/WSS/ComplementaryIntervals.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal interval transport and alternating-harmonic rank bounds for the complementary WSS determinant.",
        H("Complementary split and inert interval identities"),
        Blocks(
            Entry("band", "band", "Literal parity-restricted rational endpoint interval", "A finite integer interval with rational strict endpoints and parity constraint, contained in the specified integer bounding box.", DescribeRole.Definition),
            Entry("shift", "band_shift_sum", "Exact affine shift of a finite sum", "The shifted integer interval has shifted rational endpoints and shifted parity; the explicit finite bijection preserves the sum.", DescribeRole.Theorem),
            Entry("telescope", "boundary_telescopes", "Exact O-sum telescoping", "The interior reciprocal-power harmonic sum and the right-minus-left boundary terms give the literal shifted O-sum for both odd and even powers.", DescribeRole.Theorem),
            Entry("affine", "affine_boundary_sum", "Boundary affine transport to the actual complementary harmonic sum", "The integer affine bijection accounts for center, parity, sign and field residue; every boundary term is the actual finite-field harmonic reciprocal power.", DescribeRole.Theorem),
            Entry("beta", "actual_beta_boundary", "Actual beta boundary", "For p at least seven prime, the one-third boundary is the same-parity beta sum.", DescribeRole.Theorem),
            Entry("alpha-split", "actual_split_boundary", "Actual split alpha-prime boundary", "The three-fifths endpoint in the split class is the opposite-parity two-fifths harmonic sum.", DescribeRole.Theorem),
            Entry("alpha-inert", "actual_inert_boundary", "Actual inert alpha-prime boundary", "The one-fifth endpoint in the inert class is the opposite-parity two-fifths harmonic sum.", DescribeRole.Theorem),
            Entry("split-identity", "split_boundary_identity", "Split-prime exact residual identity", "The literal even split interval gives the negative companion field difference plus the parity harmonic correction, with all admissibility conditions proved.", DescribeRole.Theorem),
            Entry("inert-identity", "inert_boundary_identity", "Inert-prime exact residual identity", "The literal even inert interval gives the positive companion field difference plus the parity harmonic correction, with all admissibility conditions proved.", DescribeRole.Theorem),
            Entry("alternating-null", "alternatingNull", "Alternating harmonic null premise", "The even and odd first-power harmonic sums coincide. In the density argument the implication from the WSS property is the cited Nishibuchi Lemma 2.1 / Sun-Williams identity, not a native proof here.", DescribeRole.Definition),
            Entry("split-rank", "split_rank_alternating", "Split rank bound from alternating harmonic null", "For every finite split-admissible label set, the reduction of the actual rational companion matrix has rank at most the literal even interval cardinality, assuming only the explicit alternating harmonic null.", DescribeRole.Theorem),
            Entry("inert-rank", "inert_rank_alternating", "Inert rank bound from alternating harmonic null", "For every finite inert-admissible label set, the reduction of the actual rational companion matrix has rank at most the literal even interval cardinality, assuming only the explicit alternating harmonic null. The density and prime-counting argument is written-level.", DescribeRole.Theorem),
            Entry("entry-unit", "good_companion", "Actual rational matrix entry has unit denominator", "The literal reduced rational entry has prime-unit denominator under the admissibility units and gap condition.", DescribeRole.Theorem),
            Entry("scaled-rank", "scaled_rank_bound", "Actual integral diagonal scaling preserves the rank upper bound", "If an integer matrix is the exact two-sided integer diagonal scaling of the rational companion matrix, its reduction is the corresponding field diagonal product. Singular diagonal weights cannot increase rank.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("wss-complementary-intervals-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
