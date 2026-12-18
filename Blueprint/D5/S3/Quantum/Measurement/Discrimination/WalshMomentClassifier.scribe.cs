using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class WalshMomentClassifierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Even tests and hinge comparisons for literal weighted Walsh readouts",
        H("Even tests and hinge comparisons for literal weighted Walsh readouts"), Blocks(
            Describe.Lean(DescribeId.Create("dag-walsh-moment-literal-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed"),
                H("Literal selected-minus-independent is a signed finite difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the selected pair and independent four choices on every actual sign word gives one alternating translate per site, including the two measured widths. Nothing is approximated or sampled in the theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-even-tests-classified"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff"),
                H("Classify agreement on all even tests under positive widths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume every site width and both measured widths are positive. The site list may be empty. The first possible signed moment has order two plus the number of site widths. In even length the corresponding coefficient is a nonzero factorial times the product of the widths. In odd length the first even coefficient gains one order and a factor of the center shift. When the length is odd and the shift vanishes, flipping the whole sign word cancels every even test."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-one-sided-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided"),
                H("Equal second moments rule out one-sided strict hinge gain"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed sign would make the squared stop-power primitive monotone between identical endpoints. It is therefore constant, and its derivative forces the first stop-power difference to vanish on the entire interval. The argument includes the knot endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-complete-prior-classifier"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier"),
                H("The hinge gap has both strict signs outside odd centered words"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the hinge difference vanished, raising the stop-power exponent transports zero to every higher moment, contradicting the explicit separating even power. An odd centered word ties at every threshold. For every other nonempty positive word and positive measured widths, thresholds from zero to the stated radius bound give each strict hinge ordering."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-walsh-no-fixed-garbling"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone"),
                H("Fixed label-independent stochastic postprocessing cannot improve any prior"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each output maximum is no larger than the sum of the input maxima weighted by their transition probabilities to that output. If the two binary prior curves cross, neither classical record can simulate the other by one stochastic map shared by both labels."))), DescribeRole.Theorem))));
}
