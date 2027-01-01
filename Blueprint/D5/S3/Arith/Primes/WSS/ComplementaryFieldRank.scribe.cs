using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes.WSS;

internal sealed class ComplementaryFieldRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact reduction and rank factorization for the complementary rational WSS harmonic matrix.",
        H("Complementary finite-field rank"),
        Blocks(
            Entry("good", "good", "Prime-unit rational denominator", "The denominator of the reduced rational number has nonzero residue modulo p.", DescribeRole.Definition),
            Entry("sum-cast", "cast_sum", "Finite rational sum reduction", "Rational reduction commutes with this finite sum when every summand has a prime-unit denominator.", DescribeRole.Theorem),
            Entry("field-sum", "fieldS", "Actual complementary finite field sum", "The summand is the denominator coefficient multiplied by the reciprocal of the absolute signed integer numerator, raised to the given power.", DescribeRole.Definition),
            Entry("cast-sum-actual", "cast_S", "Actual reciprocal-power sum transport", "With the stated numerator units, the literal rational harmonic sum in ComplementaryDeterminant reduces to the finite field sum.", DescribeRole.Theorem),
            Entry("matrix-cast", "cast_companion", "Actual companion matrix reduction", "The rational matrix entry reduces exactly to the field entry under the corresponding unit conditions; no arbitrary choice of fraction representation is involved.", DescribeRole.Theorem),
            Entry("split-units", "split_units", "Split parity thresholds discharge the harmonic poles", "The specified split-prime class and odd/even bounds imply nonzero residues for all actual harmonic denominators.", DescribeRole.Theorem),
            Entry("inert-units", "inert_units", "Inert parity thresholds discharge the harmonic poles", "The specified inert-prime class and odd/even bounds imply nonzero residues for all actual harmonic denominators.", DescribeRole.Theorem),
            Entry("split-interval", "split_interval_units", "Split shifted denominators are units", "The actual even interval and admissible threshold imply nonzero residues of both shifted arguments.", DescribeRole.Theorem),
            Entry("inert-interval", "inert_interval_units", "Inert shifted denominators are units", "The actual even interval and admissible threshold imply nonzero residues of both shifted arguments.", DescribeRole.Theorem),
            Entry("split-gap", "split_gap_unit", "Split matrix divided-difference denominator is a unit", "Distinct admissible labels have nonzero difference of squares in the finite prime field.", DescribeRole.Theorem),
            Entry("inert-gap", "inert_gap_unit", "Inert matrix divided-difference denominator is a unit", "Distinct admissible labels have nonzero difference of squares in the finite prime field.", DescribeRole.Theorem),
            Entry("factor", "actual_field_factorization", "Rectangular complementary kernel factorization", "The E/O diagonal and divided-difference identities give the exact matrix product when the two explicit finite boundary identities share a common first-power correction.", DescribeRole.Theorem),
            Entry("rank", "actual_reduced_rank", "Rank bound for the actual rational matrix reduction", "The factorization and exact rational reduction bound the rank by the interval cardinality; the boundary identities remain explicit hypotheses at this layer.", DescribeRole.Theorem),
            Entry("split-rank", "split_rank", "Conditional split-prime rank bound", "No separate pole or factorization hypotheses remain. Only the explicit first- and second-power boundary-sum identities are premises at this layer.", DescribeRole.Theorem),
            Entry("inert-rank", "inert_rank", "Conditional inert-prime rank bound", "No separate pole or factorization hypotheses remain. The independent interval theorem supplies the finite boundary identities from the alternating harmonic hypothesis.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("wss-complementary-field-rank-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
