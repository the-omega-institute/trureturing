using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class WalshMomentClassifierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete prior comparison in the literal weighted commuting Walsh model",
        H("Complete prior comparison in the literal weighted commuting Walsh model"), Blocks(
            Describe.Lean(DescribeId.Create("dag-walsh-moment-literal-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed"),
                H("Literal selected-minus-independent is a signed finite difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the selected pair and independent four choices on every actual sign word gives one alternating translate per site, including the two measured widths. Nothing is approximated or sampled in the theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-even-tests-classified"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff"),
                H("All even tests agree exactly for odd centered words"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first possible signed moment has order two plus the number of site widths. In even length the corresponding coefficient is a nonzero factorial times the product of the widths. In odd length the first even coefficient gains one order and a factor of the center shift. When the length is odd and the shift vanishes, flipping the whole sign word cancels every even test."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-one-sided-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided"),
                H("Equal second moments rule out one-sided strict hinge gain"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed sign would make the squared stop-power primitive monotone between identical endpoints. It is therefore constant, and its derivative forces the first stop-power difference to vanish on the entire interval. The argument includes the knot endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-complete-prior-classifier"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier"),
                H("Every other positive weighted word has a strict comparison in both directions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the hinge difference vanished, raising the stop-power exponent transports zero to every higher moment, contradicting the explicit separating even power. Therefore every nonexceptional word has thresholds in the actual radius interval giving each strict ordering. Scope: nonempty positive weighted words and commuting binary readout, not arbitrary noncommuting states or diamond embeddings."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-prior-to-decision"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.actual_prior_adapter"),
                H("Each comparison threshold gives the exact paired binary Bayes score"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide the measured response by the common radius and use the matching prior bias. The score of the reliability pair is a common constant plus the literal hinge divided by twice the normalization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-no-fixed-garbling"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone"),
                H("Fixed label-independent stochastic postprocessing cannot improve any prior"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each output maximum is no larger than the stochastic average of the input maxima. If the two binary prior curves cross, neither classical record can simulate the other by one stochastic map shared by both labels."))), DescribeRole.Theorem))));
}
