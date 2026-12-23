using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class WalshCoherentAncillaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Characteristic roots and gain bounds for weighted qubit blocks",
        H("Characteristic roots and gain bounds for weighted qubit blocks"), Blocks(
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-eigenvalues"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues"),
                H("The characteristic roots of the weighted block have an exact radical"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative weights a and b and parameters r²+h²=1, the two displayed roots have the trace and determinant of the block. The roots have opposite weak signs, and the sum of their absolute values is the stated radical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-one-sided"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain"),
                H("The summed scalar score increases by at most h/2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative site weights and h≥0, each block’s radical is between the absolute weight difference and that difference plus h times the total weight. When the weights sum to one over the finite set, the summed score gain is between zero and h/2."))), DescribeRole.Theorem),
            WalshFlagLaw(), CoherentLift(), RationalWitness(), ChannelComparison())));

    private static DocumentBlock WalshFlagLaw() => new DocumentBlock.Section(
        H("The finite Walsh label laws"),
        Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) supplied the four-weight Walsh crossing and its noncommuting qubit lift. Loning integrated the four scalar trace, root and gain results. "
                + "[Original coherent construction](https://github.com/the-omega-institute/trureturing/blob/c8528da35222bc619554020d7a17efe2d550ba14/Blueprint/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.scribe.cs) "
                + "[Original Lean source](https://github.com/the-omega-institute/trureturing/blob/c8528da35222bc619554020d7a17efe2d550ba14/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean) "
                + "[Integrated scalar source](https://github.com/the-omega-institute/trureturing/blob/f67ebc1f668306220666b684e416a418c0c0930d/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean)")),
            Paragraph(Text("Use n ≥ 1 positive site widths wᵢ, positive measured widths α, β, a real center t and an initial sign σ ∈ {−1,+1}. "
                + "Take a common C > 0 with |t| + ∑ᵢ wᵢ + α + β ≤ C. For a uniform sign word ε among the N = 2ⁿ words, put x = t + ∑ᵢ εᵢwᵢ and π = σ∏ᵢ εᵢ. "
                + "The selected experiment has flag A = (ε,j), mass μ(A) = 1/(2N) and response z(A) = x + j(α + πβ). "
                + "The complete independent experiment has A = (ε,j,k), mass μ(A) = 1/(4N) and response z(A) = x + jα + kβ. Here j and k range over the two signs. "
                + "The actual observation is flag f = (A,s), including the readout sign s ∈ {−1,+1}. Keep observations distinct even when their responses coincide. "
                + "[Walsh sign sums](https://github.com/the-omega-institute/trureturing/blob/5d17ed32b873f972282bbaadfb195c73870ba2d6/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.lean#L132-L146)")),
            Paragraph(Text("For label y ∈ {−1,+1} the mass is Pᵧ(f) = μ(A)(1 + y s z(A)/C)/2. Since |z(A)| ≤ C, the masses are nonnegative. "
                + "Summing over s gives μ(A) for each label, and summing over A gives one. At prior p = P(y = +1) ∈ [0,1], write a_f = pP₊(f) and b_f = (1−p)P₋(f). "
                + "These weights are nonnegative and sum to ∑_f (a_f+b_f) = 1 in each experiment. Under binary 0–1 loss the optimal classical score is "
                + "∑_f max(a_f,b_f) = (1 + ∑_f |a_f−b_f|)/2. With q = C|2p−1| the two signs at A contribute μ(A)[1/2 + max(q,|z(A)|)/(2C)], "
                + "giving the selected-minus-independent gap as hingeGap/(2CN). "
                + "[Classical flag law and prior correspondence](https://github.com/the-omega-institute/trureturing/blob/ce61c1434f67c324ea8bdd5919dac30f9f4d0ba7/Blueprint/D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.scribe.cs#L47-L77)"))));

    private static DocumentBlock CoherentLift() => new DocumentBlock.Section(
        H("Qubit blocks and optimal success"),
        Blocks(
            Paragraph(Text("On each experiment's finite flag space use the diagonal density with entries Pᵧ(f). Tensor it with the pure qubit projector Qᵧ onto vᵧ, "
                + "where v₊ = (1,0) and v₋ = (r,h) with real r,h, h ≥ 0 and r²+h² = 1. Use the same label-to-qubit assignment for both experiments. "
                + "The resulting state ρᵧ is the direct sum over f of Pᵧ(f)Qᵧ. Each block is positive semidefinite with trace Pᵧ(f), so ρᵧ is positive semidefinite with trace one.")),
            Paragraph(Text("The weighted difference D = pρ₊ − (1−p)ρ₋ has block a_f Q₊ − b_f Q₋. With a = a_f and b = b_f its rows are "
                + "(a−br², −brh) and (−brh, −bh²). The block is Hermitian. `actual_block_trace_det` gives trace a−b and determinant −ab h². "
                + "`coherent_eigenvalues` gives the characteristic roots (a−b ± √((a−b)² + 4ab h²))/2 with opposite weak signs. "
                + "Their absolute values sum to the radical, including when a or b vanishes. The trace norm of D is the sum of these block radicals. "
                + "[Scalar trace, determinant and roots](https://github.com/the-omega-institute/trureturing/blob/5d17ed32b873f972282bbaadfb195c73870ba2d6/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean#L20-L53)")),
            Paragraph(Text("The success of a two-outcome measurement with effect 0 ≤ E ≤ I for guessing +1 is (1−p) + Re Tr(DE). "
                + "In an eigenbasis of D the diagonal of E lies in [0,1]. The projection onto the positive eigenspaces attains the sum of the positive eigenvalues, "
                + "and the other effect is I−E. Since Tr(D) = 2p−1, the optimum is (1 + ‖D‖₁)/2, which identifies it with `coherentScore`. "
                + "The atomwise classical optimum is `classicalScore`. Both formulas include the endpoint priors.")),
            Paragraph(Text("`coherent_advantage_block` bounds the radical between |a−b| and |a−b| + h(a+b), using 4ab ≤ (a+b)². "
                + "`coherent_gain` sums this over the normalized joint weights, so each experiment gains an amount g ∈ [0,h/2] at every prior. "
                + "If Δ and Δ′ are the classical and lifted selected-minus-independent gaps at the same prior, then Δ′−Δ = g_selected−g_independent ∈ [−h/2,h/2]. "
                + "Thus a signed gap of magnitude greater than h/2 retains its sign. This is the written application of the inequalities in Zhang's `coherent_crossing`. "
                + "[Block and finite-sum bounds](https://github.com/the-omega-institute/trureturing/blob/5d17ed32b873f972282bbaadfb195c73870ba2d6/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean#L55-L90) "
                + "[Original crossing implication](https://github.com/the-omega-institute/trureturing/blob/c8528da35222bc619554020d7a17efe2d550ba14/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean#L92-L96)"))));

    private static DocumentBlock RationalWitness() => new DocumentBlock.Section(
        H("An exact noncommuting Walsh witness"),
        Blocks(
            Paragraph(Text("Set the site widths to (2,2,2,2), α = 2, β = 1, t = 0, σ = +1 and C = 11. There are 64 selected and 128 complete independent observations, including s. "
                + "The priors p = 1/2 and p = 7/11 give thresholds q = 0 and q = 3. The classical selected and complete independent scores are respectively "
                + "11/16 and 59/88 at p = 1/2, and 11/16 and 123/176 at p = 7/11. Their signed gaps are 3/176 and −1/88. "
                + "At those two priors the classical independent score equals the classical score after erasing k. The lift uses the complete independent record. "
                + "[Original four-weight crossing](https://github.com/the-omega-institute/trureturing/blob/bf424fbd100af363636978cfc93d0be74a8bae84/D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.lean#L179-L201)")),
            Paragraph(Text("Use r = 16383/16385 and h = 256/16385. The identity 16383² + 256² = 16385² gives unit length and both amplitudes are positive. "
                + "Here h/2 = 128/16385 < 1/88 < 3/176. The lifted selected experiment wins strictly at p = 1/2 and the lifted complete independent experiment wins strictly at p = 7/11. "
                + "[Original rational certificate](https://github.com/the-omega-institute/trureturing/blob/c8528da35222bc619554020d7a17efe2d550ba14/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean#L98-L100)")),
            Paragraph(Text("For a common positive flag within each experiment choose ε = (+1,+1,−1,−1), j = s = +1 and also k = +1 in the independent record. "
                + "Then x = 0, π = +1 and z(A) = 3 in both. The pair (P₊(f),P₋(f)) is (7/352,1/88) in the selected experiment and (7/704,1/176) in the independent experiment. "
                + "On that flag the label-state commutator [ρ₊,ρ₋] has (0,1) entry P₊(f)P₋(f)rh, obtained by subtracting the reversed projector product. "
                + "This is strictly positive in both experiments. The commutator of the label states uses these label masses without prior weights. "
                + "[Original commutator entry](https://github.com/the-omega-institute/trureturing/blob/c8528da35222bc619554020d7a17efe2d550ba14/D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.lean#L102-L107)"))));

    private static DocumentBlock ChannelComparison() => new DocumentBlock.Section(
        H("Channel comparison and scope"),
        Blocks(
            Paragraph(Text("A single label-independent completely positive trace-preserving map Φ taking both input label states to their output counterparts cannot increase optimal success at any fixed prior. "
                + "Its trace adjoint Φ† is positive and unital, so it pulls (E,I−E) back to a valid input measurement with the same two conditional outcome probabilities. "
                + "Equivalently, linearity sends the input weighted difference D to the output weighted difference. For finite complex matrices, `positive_trace_contraction` bounds "
                + "the output trace norm by the input trace norm when D is Hermitian and Φ is positive and trace-preserving. These hypotheses hold for a CPTP map. "
                + "The prior p = 7/11 rules out selected-to-independent simulation and p = 1/2 rules out independent-to-selected simulation. "
                + "[Finite trace-norm contraction](https://github.com/the-omega-institute/trureturing/blob/5d17ed32b873f972282bbaadfb195c73870ba2d6/D5/S3/Quantum/Divergence/FaithfulConditionalGap.lean#L42-L63)")),
            Paragraph(Text("The same lift applies to two finite commuting binary experiments, using a common diagonal basis for the two labels within each experiment. "
                + "Suppose their optimal classical scores have opposite strict orderings at two priors, with positive winning margins δ₊ and δ₋, "
                + "and each experiment has an atom with positive mass under both labels. Choose 0 < h < min(1,2δ₊,2δ₋) and r = √(1−h²). "
                + "The common qubit assignment preserves both strict orderings by the signed-gap bound. The positive atom in each experiment gives a nonzero commutator, "
                + "and the two orderings exclude both simulation directions. The atom condition is automatic for finite label laws with a strict crossing, since disjoint label supports would give success one at every prior.")),
            Paragraph(Text("The retained Walsh Lean endpoints certify scalar trace and determinant, characteristic roots, the block bound and the summed gain. "
                + "The exact rational identity, strict scalar comparison and scalar commutator entry are available at Zhang's pinned source; their applications above are written. "
                + "Formal correspondence remains open for assembling the literal normalized flag laws as density states, identifying their optimized quantum success with the sums of block radicals, "
                + "and using that identification and the actual commutator to certify noncommutativity and channel incomparability for the fixed pair or the general finite lift. "
                + "The label-dependent ancilla is part of the state preparation. The conclusion concerns these finite flagged experiments. The scope leaves arbitrary noncommuting comparisons and identification with the original diamond sampler open."))));
}
