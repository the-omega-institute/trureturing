using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class WeightedCircuitParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-restricted antichain bounds for weighted circuit Walsh response and deletion loss.",
        H("Weighted circuit parity and deletion loss"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-pair-parity-trapezoid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.pairParity_trapezoid"),
                H("Fold two weighted signs into one bounded trapezoid"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Averaging the signed pair isolates an exact piecewise linear function with plateau at the smaller weight, declining to zero outside the summed-weight support."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-cube-parity-discard"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.weightedCubeParityDiscard"),
                H("Control Walsh response and deletion loss by parity rank"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The independent deletion loss is nonnegative, bounded by the signed-pair trapezoid, and their sum is bounded by the smaller weight. Among subsets of the chosen parity, positive support is an antichain, so the Lubell-Yamamoto-Meshalkin inequality uses only the largest binomial level of that parity. The displayed bound uses unnormalized finite sums."))),
                DescribeRole.Theorem),
            CommutingDensityApplication())));

    private static DocumentBlock CommutingDensityApplication() => new DocumentBlock.Section(
        H("Application to binary discrimination in a commuting density model"),
        Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) gives the finite density application in #41840 and the weighted rank bound above in #39758. "
                + "The selected experiment conditions the two recorded signs on a parity relation. The forgotten experiment is the partial trace of an independently flagged input. "
                + "Helstrom gives the binary detection precedent, and Quantum Geometry §30.5 motivates the partial trace. "
                + "https://github.com/the-omega-institute/trureturing/pull/41840 "
                + "https://github.com/the-omega-institute/trureturing/pull/39758 "
                + "https://ntrs.nasa.gov/api/citations/19690016211/downloads/19690016211.pdf "
                + "https://github.com/the-omega-institute/trureturing-books/blob/093c9813876559f1751de7f4a753da563ef9007b/books/quantum-geometry/en/ch30-s05-entanglement-and-entropy.md")),
            Paragraph(Text("Let α be any finite type with decidable equality. Put n = card α, N = card(Finset α) = 2ⁿ, and m = 1/(2N). "
                + "A flag i = (U,j) consists of U ∈ Finset α and j ∈ Fin 2. Write s(0) = 1 and s(1) = −1. "
                + "Take real a, b, t, c and w : α → ℝ, and natural p. Let x(U) = signedShift(t,w,U) = t − ∑ᵢ w(i) + ∑ᵢ∈ᵁ 2w(i). "
                + "Define ε(U) = 1 if card U mod 2 = p and −1 otherwise. The selected and erased payloads are A(U,j) = x(U) + s(j)(a + ε(U)b) and B(U,j) = x(U) + s(j)a. "
                + "The associated biases are F(i) = m A(U,j)/c and G(i) = m B(U,j)/c. The mass m sums to one over all (U,j), including when α is empty.")),
            Paragraph(Text("For any index type ι with decidable equality and real functions μ and f on ι, define ρℓ(μ,f) as the complex diagonal matrix on ι × Fin 2 "
                + "whose entry at (i,r) is (μ(i) + s(ℓ)s(r)f(i))/2, embedded in ℂ. Here ℓ ∈ Fin 2 is the label and r ∈ Fin 2 is the physical readout, distinct from the recorded signs. "
                + "For finite ι, the pointwise condition |f(i)| ≤ μ(i) gives positive semidefiniteness, and summing over r gives μ(i) for either label. Hence ∑ᵢ μ(i) = 1 gives complex trace one. "
                + "The selected and forgotten matrices are ρℓ(m,F) and ρℓ(m,G). In the independent input, i = (U,j) is joined by k ∈ Fin 2, "
                + "with μ(i,k) = m/2 and f(i,k) = (m/2)(B(U,j) + s(k)b)/c. Its matrix uses the factor order ((i,k),r).")),
            Paragraph(Text("For either label in the independent density experiment, the mass at (i,k) after summing r is m/2. Thus k is uniform given i. "
                + "The parity event chooses k = j when ε(U) = 1 and the opposite sign when ε(U) = −1. Its mass is m/2 at each i and 1/2 in total. "
                + "Taking that block and doubling it gives ρℓ(m,F) after dropping k, since s(k) = ε(U)s(j) on the event. Off-diagonal entries of the selected block are zero.")),
            Paragraph(Text("The generic partial-trace identity takes ι and κ in arbitrary independent type universes, with decidable equality on both and only κ finite. "
                + "For any real μ and f on ι × κ, and any u,v ∈ ι × Fin 2, the entry ∑ₖ ρℓ(μ,f)[((u.1,k),u.2), ((v.1,k),v.2)] "
                + "equals the (u,v) entry of ρℓ(i ↦ ∑ₖ μ(i,k), i ↦ ∑ₖ f(i,k)). "
                + "This is partialTraceRight from PartialTraceMutualInformation after moving κ to the last factor on both axes. "
                + "At u = v the real diagonal entries add before the complex embedding. At u ≠ v the two joint indices differ for every k, so both sides are zero. "
                + "In the independent input the two k blocks sum to mass m and their s(k)b terms cancel to give G. This yields ρℓ(m,G) as a literal matrix identity for arbitrary real scales c with Lean's total division.")),
            Paragraph(Text("The selected density proof uses c > 0 and |A(U,j)| ≤ c for every U,j. The forgotten density proof uses c > 0 and |B(U,j)| ≤ c for every U,j. "
                + "Each bound gives |F| ≤ m or |G| ≤ m, respectively. A single sufficient hypothesis for all three density proofs is c > 0, 0 ≤ b ≤ a, and |x(U)| + a + b ≤ c for every U. "
                + "The triangle inequality bounds the selected, erased and independent payloads by |x(U)| + a + b. "
                + "The independent trace uses ∑ᵢ∑ₖ m/2 = 1. These give positive semidefiniteness and complex trace one for both labels in all three cases.")),
            Paragraph(Text("An effect is any complex square matrix E of the indicated size with E and I−E positive semidefinite. "
                + "On any finite index type with decidable equality, for a real diagonal witness D = diag(d), the maximum of Re Tr(DE) over all effects is ∑ᵢ max(d(i),0). "
                + "The upper bound uses CompleteHockeyStickRefutation.effect_le_posTrace with 0 ≤ E ≤ I and cyclicity of trace. "
                + "EntropyProductionCoherenceDeletionIdentity.cfc_diagonal identifies the positive-part trace with that sum. "
                + "The literal attaining effect is diag(i ↦ if 0 ≤ d(i) then 1 else 0), including a 1 at each zero entry. "
                + "The diagonal identities verify that it is Hermitian and idempotent and that its score is the stated sum.")),
            Paragraph(Text("Define bias(μ,f,E) = Re Tr((ρ₀(μ,f)−ρ₁(μ,f))E). The difference matrix has diagonal s(r)f(i). "
                + "The two positive parts at each i sum to |f(i)|, so the attained bias optimum is ∑ᵢ |f(i)| for arbitrary μ,f. "
                + "Apply the projection to d(i,r) = s(r)F(i) and d(i,r) = s(r)G(i) to obtain the respective optima over all effects.")),
            Paragraph(Text("For c > 0 and 0 ≤ b ≤ a, the exact selected-minus-forgotten bias optimum is ∑ᵢ |F(i)| − ∑ᵢ |G(i)| = S/(N c), "
                + "where S = ∑ over U ∈ Finset α of [ε(U) pairParity(a,b,x(U)) + discardTent(a,b,x(U))]. "
                + "For each U, averaging the selected absolute payload over j and subtracting the erased average gives the bracketed summand by discardTent_actual and the definition of pairParity. "
                + "The uniform mass produces the factor 1/N. For the cap, additionally assume a ≤ w(i) for every i ∈ α, and let M be a natural number "
                + "such that for every natural h ≤ n with h mod 2 = p, choose(n,h) ≤ M. weightedCubeParityDiscard gives S ≤ (M : ℝ)b and hence the bias gap is at most M b/(N c). "
                + "The cap uses these weight and rank conditions together with c > 0 and 0 ≤ b ≤ a. The pointwise density conditions enter the probability interpretation.")),
            Paragraph(Text("For any E and ∑ᵢ μ(i) = 1, the equal-prior trace expression [Re Tr(ρ₀E) + Re Tr(ρ₁(I−E))]/2 equals (1 + bias(μ,f,E))/2. "
                + "The identity follows by expanding I−E and using Tr(ρ₁) = 1. At the two attaining effects the trace scores are (1 + ∑ᵢ |F(i)|)/2 and (1 + ∑ᵢ |G(i)|)/2. "
                + "Under the gap hypotheses their signed selected-minus-forgotten difference is exactly S/(2N c), and under the cap hypotheses it is at most M b/(2N c).")),
            Paragraph(Text("Zhang reports exact controls on 1,296 comparison pairs, 217,728 diagonal marginal identities and 364 sharp rank instances. "
                + "The reported four-coordinate example with a = 2, b = 1, all weights 2 and t = 0 has success gap 3/176, which becomes zero if the two experiments are conflated. "
                + "An independent rational check at even parity and c = 11 gives optimal biases 3/8 and 15/44, hence the same gap 3/176 and equality in the cap at M = 6. "
                + "The original counts and fixture remain author-reported. "
                + "https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7522826750 "
                + "https://github.com/the-omega-institute/trureturing/pull/41840")),
            Paragraph(Text("The application uses uniform mark and sign masses, equal label priors, and diagonal states. "
                + "Nonuniform odds belong to the separate scalar rank work in #45582, arbitrary priors to the prior and reliability work in #45514, and the coherent extension to #42143. "
                + "The original Reg audit remains unpublished. It would need an enrollment that retains the sector-conditioned state and the independent pre-trace state and observes the actual optimized effect readout. "
                + "https://github.com/the-omega-institute/trureturing/pull/45582 "
                + "https://github.com/the-omega-institute/trureturing/pull/45514 "
                + "https://github.com/the-omega-institute/trureturing/pull/42143 "
                + "https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7868965627"))));
}
