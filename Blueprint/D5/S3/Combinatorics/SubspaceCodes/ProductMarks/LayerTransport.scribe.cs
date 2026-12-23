using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes.ProductMarks;

internal sealed class LayerTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent rank transport for literal independent mark odds",
        H("Adjacent rank transport for literal independent mark odds"), Blocks(
            Describe.Lean(DescribeId.Create("actual-adjacent-coupling"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.actual_adjacent_coupling"),
                H("Actual adjacent product-rank coupling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two stated marginals are the literal normalized rank slices of independent configurations. The three-branch law is nonnegative and supported on adding a single coordinate, including boundary ranks. The classical stochastic-covering principle is used to supply the weighted Walsh consumer in the paired module."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coefficient-is-slice-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.coefficient_is_slice_mass"),
                H("Rank coefficients are actual slice weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recurrence for each coefficient is the exact finite sum of the product weights over that rank, not a definition of an assumed conditional law."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Three-branch extension and its marginals"), Blocks(
                Paragraph(Text("Let Ω be any type with [Fintype Ω] and [DecidableEq Ω], p,q ∈ ℝ arbitrary, l,m,r : Ω → ℝ and L,R : Ω → Ω → ℝ. "
                    + "Write E((x,i),(y,j)) = extendCoupling(p,q,m,L,R)((x,i),(y,j)) for i,j ∈ Fin 2 = {0,1}. "
                    + "The four bit pairs give E((x,0),(y,0)) = (1−q)R(x,y), E((x,0),(y,1)) = (q−p)m(x) if x=y and 0 otherwise, "
                    + "E((x,1),(y,0)) = 0, and E((x,1),(y,1)) = pL(x,y). "
                    + "The diagonal branch adds the new coordinate while retaining the old configuration.")),
                Paragraph(Text("The original extendCoupling_rows assumes ∑ᵧ L(x,y) = l(x) and ∑ᵧ R(x,y) = m(x) for every x ∈ Ω. "
                    + "For every x and i, ∑ over (y,j) ∈ Ω × Fin 2 of E((x,i),(y,j)) is (1−p)m(x) if i=0 and p l(x) if i=1. "
                    + "Split the product sum over j=0,1. At i=0 the R row contributes (1−q)m(x), and the sum of the diagonal term over y is (q−p)m(x) because only y=x contributes. "
                    + "Their sum is (1−p)m(x). At i=1 the j=0 branch vanishes and the j=1 branch contributes p∑ᵧ L(x,y) = p l(x).")),
                Paragraph(Text("Independently, the original extendCoupling_columns assumes ∑ₓ L(x,y) = m(y) and ∑ₓ R(x,y) = r(y) for every y ∈ Ω. "
                    + "For every y and j, ∑ over (x,i) ∈ Ω × Fin 2 of E((x,i),(y,j)) is (1−q)r(y) if j=0 and q m(y) if j=1. "
                    + "Split over i=0,1. At j=0 the i=1 branch vanishes and the i=0 branch contributes (1−q)∑ₓ R(x,y) = (1−q)r(y). "
                    + "At j=1 summing the diagonal term over x gives (q−p)m(y), and the L column contributes p m(y). Their sum is q m(y). "
                    + "Both identities follow by finite-sum distributivity and ring arithmetic for unrestricted real data, with no nonnegativity, normalization, support or ordering assumptions. "
                    + "The original proofs are in Wenlin Zhang's [source at the original head](https://github.com/the-omega-institute/trureturing/blob/fcfb11b01b333cecbdcae9c51e4af7dc27429d03/D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.lean#L65-L113).")),
                Paragraph(Text("The retained private row_scaled and col_scaled use the corresponding equalities after multiplication by p for L and 1−q for R. "
                    + "The unscaled hypotheses above imply those equalities directly. For actual rank transport, let w be the old list of positive odds, λ > 0 the added odds, "
                    + "eₖ(w) = rankCoefficient(w,k), and 0 ≤ k < length(λ::w) an integer. Write μₛ = conditionalRankMass(w,s). "
                    + "The lower and upper inclusion rates are p = λeₖ₋₁(w)/eₖ(λ::w) and q = λeₖ(w)/eₖ₊₁(λ::w). "
                    + "Use l=μₖ₋₁, m=μₖ, r=μₖ₊₁, with L transporting k−1 to k and R transporting k to k+1 where those old ranks exist. "
                    + "At k=0 we have p=0 and take L=0. At k=length(w) we have q=1 and take R=0. The scaled equalities hold in both cases. "
                    + "Log concavity orders the inclusion rates. Nonnegative L,R,m and 0 ≤ p ≤ q ≤ 1 give nonnegativity of E. "
                    + "Old cover support of L,R gives new cover support by the three branches. The actual_blend identities identify the row and column sums with the normalized rank-k and rank-(k+1) masses for λ::w. "
                    + "[Retained construction](https://github.com/the-omega-institute/trureturing/blob/60cff738458062297257c4190ea958112113aa85/D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.lean#L360-L471).")),
                Paragraph(Text("Wenlin Zhang (AlyciaBHZ) authored the weighted-layer transport and circuit proof in #41853, building on his weighted Walsh rank bound in #39758. "
                    + "[Original proof commit](https://github.com/the-omega-institute/trureturing/commit/4db475ce815e024dc442c3d6d64d1277688c44cb) · "
                    + "[Weighted Walsh rank bound](https://github.com/the-omega-institute/trureturing/blob/e76311afbd0840df15ea5e862290ae8537931e20/D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.lean).")),
                Paragraph(Text("The classical stochastic covering result for adjacent ranks of a strong Rayleigh measure with both conditioning events of positive mass is Pemantle–Peres, Proposition 2.3, "
                    + "citing Borcea–Brändén–Liggett, Theorem 4.19. "
                    + "[Pemantle–Peres](https://arxiv.org/html/1108.0687v3#S2.Thmthm3) · "
                    + "[Borcea–Brändén–Liggett](https://arxiv.org/html/0707.2340v2#S4.Thmtheorem19).")),
                Paragraph(Text("Here the actual adjacent transports propagate upward shadows to bound antichain mass without a joint all-rank chain. "
                    + "The paired CircuitParity module applies this to the literal weighted Walsh/deletion readout. "
                    + "For positive odds w, 0 ≤ b ≤ a and physical residual weights ≥ a, the unnormalized cap is M b for any M ≥ 0 bounding eₖ(w) over ranks 0 ≤ k ≤ length(w) of the selected parity. "
                    + "These are coefficients of ∏ᵢ(1+wᵢz), giving the Poisson-binomial rank masses after division by ∏ᵢ(1+wᵢ). "
                    + "Equal physical residual weights a and shift a(length(w)−2k) attain the coefficient times b for any eligible rank k. "
                    + "Prior odds w and physical shift weights are independent parameters, so changing the odds can change the maximizing eligible rank and the sharp cap for the same physical experiment.")),
                Paragraph(Text("#41853 reports an independent Fraction replay of 387 odds fixtures, "
                    + "34,683 covering edges, 24,006 marginal checks and 774 sharp parity saturations. "
                    + "The reported local nonuniform density, partial-trace and optimal-success extension depends on the #41840 density model and remains outside this scalar result's scope, as does a general diamond sampler law. "
                    + "[Original replay report](https://github.com/the-omega-institute/trureturing/pull/41853) · "
                    + "[Pinned #41840 density model](https://github.com/the-omega-institute/trureturing/blob/4c9b00422f8113c32d7fae338744d44fbe0918f8/D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.lean).")),
                Paragraph(Text("The source-owner §3.9 registration remains open pending a typed enrollment for odds-conditioned weighted rank fibers and for interventions changing prior odds while retaining physical shifts. "
                    + "The uniform-count template cannot express that distinction. Validated Reg binding evidence is still required. "
                    + "[Original scope and registration boundary](https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7523513236).")))))));
}
