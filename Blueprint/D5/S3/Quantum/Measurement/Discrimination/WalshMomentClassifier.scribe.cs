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
                Blocks(Paragraph(Text("Each output maximum is no larger than the sum of the input maxima weighted by their transition probabilities to that output. If the two binary prior curves cross, neither classical record can simulate the other by one stochastic map shared by both labels."))), DescribeRole.Theorem),
            BinaryDecisionApplication())));

    private static DocumentBlock BinaryDecisionApplication() => new DocumentBlock.Section(
        H("Application to finite binary decisions at arbitrary priors"),
        Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) supplied the weighted Walsh kernel in #39758, the four-weight prior crossing in #42033, "
                + "and the arbitrary-parameter comparison in #42072. Loning integrated the scalar results above and the common stochastic-map inequality in #45514. "
                + "https://github.com/the-omega-institute/trureturing/pull/39758 "
                + "https://github.com/the-omega-institute/trureturing/pull/42033 "
                + "https://github.com/the-omega-institute/trureturing/pull/42072 "
                + "https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7544485171 "
                + "https://github.com/the-omega-institute/trureturing/pull/45514")),
            Paragraph(Text("Take a list l = (w₁, …, wₙ) of n ≥ 1 positive site widths, measured widths a,b > 0, a real center t, and either initial parity sign σ ∈ {−1,+1}. "
                + "Use a common radius C > 0 with |t| + ∑ᵢ wᵢ + a + b ≤ C. Draw a site sign word ε uniformly from the N = 2ⁿ words in {−1,+1}ⁿ. "
                + "For that word put x = t + ∑ᵢ εᵢwᵢ and π = σ ∏ᵢ εᵢ. The selected record has an equiprobable sign j and observes the flag A = (ε,j), "
                + "with response r(A) = x + j(a + πb). The complete independent record has four equiprobable sign pairs (j,k) and observes A = (ε,j,k), "
                + "with response r(A) = x + ja + kb. Keep the distinct flags even when their responses coincide. The radius bound gives |r(A)| ≤ C in both records. "
                + "These are the sign-word sums in cubeSum, with σ given by signValue of the initial Boolean in Lean. "
                + "https://github.com/the-omega-institute/trureturing/blob/8cb638b46afe601068255bf34e5e5415d9edfc2d/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.lean#L132-L146")),
            Paragraph(Text("Write μ(A) = 1/(2N) for a selected flag and 1/(4N) for a complete independent flag. "
                + "For either label y ∈ {−1,+1}, the observation is (A,s), where the physical readout sign s ∈ {−1,+1} has joint law "
                + "Pᵧ(A,s) = μ(A)(1 + y s r(A)/C)/2. Each entry is nonnegative by the radius bound. Summing over s gives μ(A) for either label, "
                + "and summing over the flags then gives one.")),
            Paragraph(Text("Let p = P(y = +1) ∈ [0,1]. Under binary 0–1 loss, comparing pP₊(A,s) and (1−p)P₋(A,s) at each atom attains the optimal success probability. "
                + "For u = r(A)/C, the difference between the two unscaled weighted masses is 2p−1 + s u. Using max(v,w) = (v + w + |v−w|)/2 "
                + "and |d+u| + |d−u| = 2 max(|d|,|u|), the sum of the two atomwise maxima at A is μ(A)[1/2 + max(q,|r(A)|)/(2C)], "
                + "where q = C|2p−1|. Zhang's optBinary and paired_bayes_hinge give the paired identity over real inputs on the #42072 source branch. "
                + "Its actual_prior_adapter gives the scaling on p = (1+q/C)/2 for C > 0 and q ≥ 0. The probability interpretation uses q ≤ C and |r(A)| ≤ C. "
                + "https://github.com/the-omega-institute/trureturing/blob/120258d7b3da707c26236f4f4a8b45509ec874d3/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.lean#L550-L594")),
            Paragraph(Text("Averaging max(q,|r|) over the signs at each word gives the selected and independent terms of readoutGap. "
                + "The constants 1/2 cancel, and averaging over the N words gives selected minus complete independent optimal success equal to "
                + "hingeGap(l,a,b,t,initial parity,q)/(2 C N). Every q ∈ [0,C] is realized by p = (1±q/C)/2, covering both halves of the prior interval. "
                + "At q = C the priors are 0 and 1, and both records have success one. "
                + "https://github.com/the-omega-institute/trureturing/blob/8cb638b46afe601068255bf34e5e5415d9edfc2d/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.lean#L469-L475")),
            Paragraph(Text("With these hypotheses, full_literal_prior_classifier gives equal optimal success for every prior exactly when n is odd and t = 0. "
                + "For even n, and for odd n with t ≠ 0, each record has strictly higher optimal success at some prior. "
                + "In either crossing case, a single fixed matrix shared by both labels, with nonnegative entries and each row summing to one, cannot map both label laws "
                + "from either record to the other. Otherwise stochastic_bayes_monotone applied to the two mass arrays would order the two success curves at every prior. "
                + "https://github.com/the-omega-institute/trureturing/blob/8cb638b46afe601068255bf34e5e5415d9edfc2d/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.lean#L527-L556")),
            Paragraph(Text("Zhang's fixed witness in #42033 has l = (2,2,2,2), a = 2, b = 1, t = 0, σ = +1, and C = 11. "
                + "At p = 1/2 and p = 7/11 the thresholds are q = 0 and q = 3, and the selected-minus-complete-independent success gaps are 3/176 and −1/88, respectively. "
                + "At those two priors the complete independent score also equals the score obtained by erasing k. "
                + "https://github.com/the-omega-institute/trureturing/blob/bf424fbd100af363636978cfc93d0be74a8bae84/D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.lean#L179-L201")),
            Paragraph(Text("For #42072 Zhang reports enumerating 10,890 parameter configurations, 48,852 moment tests and 100,722 actual threshold knots, "
                + "with 1,638 ties and 9,252 crossings. These counts describe the supplier's enumeration. The classification uses the hypotheses above. "
                + "https://github.com/the-omega-institute/trureturing/pull/42072")),
            Paragraph(Text("For the commuting interpretation, suppose each record is realized by two positive semidefinite trace-one operators ρ₊ and ρ₋ "
                + "diagonal in a common finite basis indexed by (A,s), with diagonal entries exactly P₊(A,s) and P₋(A,s). "
                + "The effect E for guessing +1 satisfies 0 ≤ E ≤ I, so its success is (1−p) + Re Tr(DE) for D = pρ₊ − (1−p)ρ₋. "
                + "Only the diagonal entries of E enter this expression and each lies in [0,1]. The diagonal projection onto the positive entries of D attains the atomwise maximum. "
                + "Zhang's #41840 application, incorporated through #45786, gives the equal-prior diagonal precedent for the selected and erased records. "
                + "https://github.com/the-omega-institute/trureturing/pull/41840 "
                + "https://github.com/the-omega-institute/trureturing/pull/45786 "
                + "https://github.com/the-omega-institute/trureturing/blob/8cb638b46afe601068255bf34e5e5415d9edfc2d/Blueprint/D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.scribe.cs#L24-L82")),
            Paragraph(Text("The normalization, paired Bayes calculation and identification of the aggregate success gap are a written application of the supplier algebra "
                + "and the delivered scalar classifier. The paired identity and prior adapter belong to the supplier branch. "
                + "On dev the formal correspondence remains open for the two normalized finite label laws, their optimal decisions, "
                + "and the exact identification of their score difference with the scaled hinge gap. The conditional operator reading also leaves open a formal diagonal realization "
                + "of both records and its correspondence with the finite decision optimum. This scope is the finite commuting model with the stated observations and diagonal realization."))));
}
