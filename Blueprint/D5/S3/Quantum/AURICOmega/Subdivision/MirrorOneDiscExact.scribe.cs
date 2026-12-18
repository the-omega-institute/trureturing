using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorOneDiscExactDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscExact.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a complex tau the one-disc condition |tau|^k < Re h^k(1) for every k >= 1, where h(s) = tau s + 2, implies its instances k = 2 and k = 3, and for Re tau <= 0 it is implied by them; these instances are (Im tau)^2 < 1 + Re tau and |tau|^3 + (2 + 3 Re tau) |tau|^2 < (1 + Re tau)(2 + 4 (Re tau)^2); the proof rests on a nesting lemma (if h^m of the closed unit disc about 1 lies in a combination of its earlier images whose weights sum to at most 1, those after the first being nonnegative with sum at most 1, the condition is decided by the instances k < m, and k = m when the weights sum to the weight of the first image), and for an embedding sigma of Q(lam) with Re sigma(lam) <= 0 the two inequalities, written in Re sigma(lam), Im sigma(lam) and |sigma(lam)|, imply that the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list.",
        H("The exact one-disc region on the closed left half-plane"),
        Blocks(
            Paragraph(Text(
                "Let tau be a complex number and h(s) = tau s + 2. The frozen condition OneDisc tau of MirrorConjugateDisc asks |tau|^k < Re h^k(1) for every k >= 1, that is, infinitely many inequalities. " +
                "Write e_k = h^k(1), so e_0 = 1, e_1 = tau + 2, e_2 = tau^2 + 2 tau + 2, e_3 = tau^3 + 2 tau^2 + 2 tau + 2 and e_4 = tau^4 + 2 tau^3 + 2 tau^2 + 2 tau + 2; " +
                "write a = Re tau, b = Im tau, n = |tau|^2 = a^2 + b^2, rho = |tau| and M_k = Re e_k - rho^k, so M_0 = 0 and OneDisc tau says M_k > 0 for every k >= 1.")),
            Paragraph(Text(
                "The question. The frozen mirrorStep_hits_iff_of_oneDisc says that the mirror line of lam has only the trivial list of hitting rational starts when lam has a conjugate y = sigma(lam) with Re y <= 0 and OneDisc (1 / y). " +
                "Since Re y <= 0 exactly when Re (1 / y) <= 0, the reach of that criterion is the set of tau with Re tau <= 0 and OneDisc tau. " +
                "The frozen modules cover the real axis (oneDisc_neg_real_iff) and the disc |tau| <= 1/2 (oneDisc_of_norm_le_half). " +
                "This module answers the question on the whole closed left half-plane: of the infinitely many inequalities exactly those with k = 2 and k = 3 matter.")),
            Paragraph(Text(
                "Literature. OneDisc is a definition of this repository, and the classification is derived in this repository; the search covered the frozen mirror-line modules of this repository and their registered layers. " +
                "No source stating it was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-exact-nest"),
                DeclarationHandle.Create(Module + "oneDisc_iff_of_nest"),
                H("Nesting lemma"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let m be a natural number and mu_0, ..., mu_{m-1} real weights such that mu_1, ..., mu_{m-1} are nonnegative with mu_1 + ... + mu_{m-1} <= 1, such that mu_0 + ... + mu_{m-1} <= 1, and such that |e_m - sum_{j<m} mu_j e_j| + rho^m <= sum_{j<m} mu_j rho^j (the nesting inequality). " +
                        "Then OneDisc tau holds if and only if rho^k < Re e_k for every k with 1 <= k < m, and also for k = m when mu_1 = ... = mu_{m-1} = 0 (equivalently, when the weights sum to mu_0).")),
                    Paragraph(Text(
                        "Geometric reading. h^j maps the closed unit disc D about 1 onto the closed disc of radius rho^j about e_j. " +
                        "The nesting inequality says that the disc h^m(D) lies in the combination sum_j mu_j h^j(D) of the earlier discs: its centre is within the slack sum_j mu_j rho^j - rho^m of the combined centre. " +
                        "OneDisc tau says that each disc h^k(D), k >= 1, lies in the open right half-plane, and for nonnegative weights of sum 1 a combination of discs in that half-plane lies in it.")),
                    Paragraph(Text(
                        "Proof. The direction from OneDisc tau is immediate. Reduction to weights of sum 1: write s = mu_0 + ... + mu_{m-1} and replace mu_0 by mu_0 + (1 - s). " +
                        "The new weights sum to 1, the new mu_0 equals 1 - (s - mu_0) >= 0, and the other weights are unchanged. Since e_0 = 1, the left side of the nesting inequality grows by at most 1 - s and its right side by exactly 1 - s, so the nesting inequality still holds; " +
                        "the new mu_0 equals 1 exactly when s = mu_0. The nesting inequality is monotone in mu_0, so for given mu_1, ..., mu_{m-1} the weakest hypothesis is the choice of mu_0 with sum 1.")),
                    Paragraph(Text(
                        "Weights of sum 1. Let the weights be nonnegative of sum 1 and write d_k = e_{k+m} - sum_{j<m} mu_j e_{k+j}. " +
                        "Since e_{i+1} = tau e_i + 2 and the weights sum to 1, d_{k+1} = tau d_k, so d_k = tau^k d_0. " +
                        "Taking real parts, Re e_{k+m} = sum_j mu_j Re e_{k+j} + Re (tau^k d_0) >= sum_j mu_j Re e_{k+j} - rho^k |d_0|, and the hypothesis bounds rho^k |d_0| by sum_j mu_j rho^{k+j} - rho^{k+m}; " +
                        "this is the margin inequality sum_{j<m} mu_j M_{k+j} <= M_{k+m} for every k, which does not use the signs of the weights. " +
                        "Now M_N > 0 for every N >= 1 by strong induction on N. For N < m this is the hypothesis. For N > m take k = N - m >= 1: the right side of the margin inequality is a combination with nonnegative weights of sum 1 of the positive M_{k+j}. " +
                        "For N = m and mu_0 != 1 take k = 0: M_0 = 0, the remaining weights have positive sum 1 - mu_0, and they multiply the positive M_1, ..., M_{m-1}. For N = m and mu_0 = 1 the instance k = m is a hypothesis.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "The sign condition on mu_1, ..., mu_{m-1} cannot be dropped: rho = 21/25, tau = rho i, m = 3, mu = (rho^2, -rho^2, 1); the identity tau^3 = rho^2 - rho^2 tau + tau^2 gives e_3 = sum_j mu_j e_j, the nesting inequality reads rho^3 <= 2 rho^2 - rho^3, the weights sum to 1, which is not mu_0, the instances k = 1, 2 hold, but Re e_3 = 2 - 2 rho^2 = 0.5888 < rho^3 = 0.592704. " +
                        "The bound mu_0 + ... + mu_{m-1} <= 1 cannot be dropped: for m = 1, mu_0 = 3 and tau = (9/10) i the nesting inequality is |-1 + (9/10) i| + 9/10 <= 3, the right side of the conclusion asks only for k = 1 (9/10 < 2), and OneDisc tau fails at k = 3 (729/1000 is not less than Re e_3 = 19/50). That 1 is the least such bound for every m is not claimed. " +
                        "The instance k = m when the weights sum to mu_0 cannot be dropped: for m = 1, mu_0 = 1 and tau = -1 the nesting inequality |1 - 1| + 1 <= 1 holds and OneDisc (-1) fails. " +
                        "The nesting inequality cannot be dropped: for tau = (21/25) i, m = 2 and mu = (1, 0) the instances k = 1, 2 hold and OneDisc tau fails at k = 3. " +
                        "The bound mu_1 + ... + mu_{m-1} <= 1 restricts only when mu_0 < 0. Whether it can be dropped is open; by the monotonicity above it is the question whether the case of weights of sum 1 survives a negative mu_0. " +
                        "For m = 2 and weights of sum 1 it does: e_2 - mu_0 - mu_1 e_1 = (tau + 1)(tau + mu_0), and with mu_0 < 0 the nesting inequality holds only for tau = -1 and tau = -mu_0, where the equivalence is true (hand computation). " +
                        "The example with tau = -1, m = 1 and mu_0 = 1 is compiled in the registration of this lemma; the others are hand computations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-exact-classification"),
                DeclarationHandle.Create(Module + "oneDisc_iff_of_re_nonpos"),
                H("The one-disc region on the closed left half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write (C2) for b^2 < 1 + a and (C3) for rho^3 + (2 + 3 a) n < (1 + a)(2 + 4 a^2). For every tau, OneDisc tau implies C2 and C3. If Re tau <= 0, then C2 and C3 imply OneDisc tau.")),
                    Paragraph(Text(
                        "Proof of the first half. Since tau^2 = 2 a tau - n, Re e_2 = a^2 - b^2 + 2 a + 2 and M_2 = 2 (1 + a - b^2), so the instance k = 2 is C2. " +
                        "Re e_3 = 4 a^3 + 4 a^2 + 2 a + 2 - (2 + 3 a) n, so M_3 = (1 + a)(2 + 4 a^2) - (2 + 3 a) n - rho^3 and the instance k = 3 is C3.")),
                    Paragraph(Text(
                        "Proof of the second half. For weights mu write R(x) = (x^m - sum_j mu_j x^j) / (x - 1); then e_m - sum_j mu_j e_j = (1 + tau) R(tau) and sum_j mu_j rho^j - rho^m = (1 - rho) R(rho), so the nesting condition becomes |1 + tau| |R(tau)| <= (1 - rho) R(rho). " +
                        "C2 gives a > -1 and n < 1 + a + a^2 <= 1, so rho < 1, and the instance k = 1 holds (n < a^2 + a + 1 < (a + 2)^2). " +
                        "Two identities are used: |1 + tau|^2 = 1 + 2 a + n and |tau + n| = rho |1 + tau| (squared, n + 2 a n + n^2 = n (1 + 2 a + n)). Write P = 1 + 2 a + 4 a^2 - n. " +
                        "The weights come in three families; each makes R(tau) a real multiple of tau + n, so that the two sides of the nesting condition differ by an explicit expression. The nesting lemma then reduces OneDisc tau to the instances k = 1, 2 (family A) or k = 1, 2, 3 (families B and C), since in each family the weights sum to 1 and mu_0 != 1.")),
                    Paragraph(Text(
                        "Family A: a <= -1/2, using C2 only, m = 3. Let r = 2 n (1 + a) and mu = (r, 1 - r, 0); 0 <= r < 2 (1 + a)(1 + a + a^2) <= 2 (1 + a) <= 1. " +
                        "Then R(x) = x^2 + x + r and R(tau) = (1 + 2 a)(tau + n), so |e_3 - sum_j mu_j e_j| = -(1 + 2 a) rho (1 + 2 a + n), and R(rho) = rho (1 + 3 rho + 2 a rho). The two sides of the nesting condition differ by " +
                        "rho (1 - rho)(1 + 3 rho + 2 a rho) + (1 + 2 a) rho (1 + 2 a + n) = 2 rho [(1 + a)(a + rho) + (1 + a + a^2 - n)], " +
                        "where 1 + a > 0, a + rho >= 0 and the last term is positive by C2. So on this part OneDisc tau is equivalent to C2 alone; C3 follows from the first half.")),
                    Paragraph(Text(
                        "Family B: -1/2 <= a <= 0 and P >= 0, m = 4, exact nesting. Let mu = (n (1 + 2 a), -2 a (1 + 2 a + n), P, 0): the weights are nonnegative, their sum is 1, and " +
                        "x^4 - sum_j mu_j x^j = (x - 1)(x + 1 + 2 a)(x^2 - 2 a x + n). Hence R(tau) = 0, R(rho) = 2 rho (rho - a)(rho + 1 + 2 a) >= 0, and the nesting condition holds; mu_0 = n (1 + 2 a) <= n < 1.")),
                    Paragraph(Text(
                        "Family C: -1/2 <= a <= 0 and P <= 0, m = 4. Let r = n ((2 a + 1)^2 + 1 - n) and mu = (r, 1 - r, 0, 0); since (2 a + 1)^2 + 1 lies in [1, 2] and n < 1, 0 <= r <= n (2 - n) < 1. " +
                        "Then R(x) = x^3 + x^2 + x + r and R(tau) = P (tau + n), so |e_4 - sum_j mu_j e_j| = -P rho (1 + 2 a + n), and R(rho) = rho (1 + 3 rho + n - rho^3 + 4 a rho (1 + a)). The two sides differ by " +
                        "rho (1 - rho)(1 + 3 rho + n - rho^3 + 4 a rho (1 + a)) + P rho (1 + 2 a + n) = rho [M_3 + (a + rho)((2 a + 1)^2 + 1 - n)], " +
                        "where M_3 > 0 is C3, a + rho >= 0 and the last factor is positive.")),
                    Paragraph(Text(
                        "The three families cover every tau with Re tau <= 0, C2 and C3: a <= -1/2 is family A, and for a >= -1/2 the sign of P selects family B or family C.")),
                    Paragraph(Text(
                        "The half-plane condition cannot be dropped. At tau = 3/10 + (4/5) i, C2 reads 0.64 < 1.3 and C3 reads rho^3 + 2.9 * 0.73 = 2.7407... < 3.068, while Re e_4 = 0.4741 < rho^4 = 0.5329, so OneDisc tau fails at k = 4. " +
                        "Both facts at this point (C2 and C3 hold, OneDisc tau fails at k = 4) are compiled in the registration of this theorem. " +
                        "Re tau <= 0 is not the largest set on which C2 and C3 imply OneDisc tau (float reading, not compiled): on a grid of 0 < Re tau <= 0.6, the points satisfying C2 and C3 at which OneDisc tau fails start near Re tau = 0.202 (at tau = 0.202 + 0.841 i the first failing instance is k = 4). " +
                        "The proof by the nesting lemma does not extend to a strip 0 < Re tau <= c (hand derivation, not compiled): at a real tau = rho in (0, 1) one has OneDisc tau, since e_k >= 2 > rho^k, " +
                        "but the nesting condition reads (1 + rho) R(rho) <= (1 - rho) R(rho), and R(rho) >= rho^(m - 1) > 0 for every weight vector that the nesting lemma allows (after mu_0 is raised to make the sum 1), so no such weights exist there. " +
                        "For the three families at such tau: the weight mu_1 = -2 rho (1 + rho)^2 of family B is negative, and the two sides of the nesting condition differ by -2 rho^2 (1 + rho)(1 + 2 rho) in family A and by -2 rho^2 (1 + rho)(1 + 2 rho + 3 rho^2) in family C.")),
                    Paragraph(Text(
                        "Both inequalities are needed (exact rational computations, not compiled). " +
                        "At tau = (9/10) i, C2 holds (81/100 < 1) and C3 fails (729/1000 + 162/100 = 2.349, not less than 2). " +
                        "At tau = -99/100 + (1/5) i, |tau| = 101/100, C3 holds (0.040804 < 0.059204) and C2 fails (1/25, not less than 1/100); there the instance k = 1 also fails, with equality |tau| = Re e_1 = 101/100.")),
                    Paragraph(Text(
                        "Relation to the frozen statements (hand derivations, not compiled). On the nonpositive real axis, tau = -t with 0 <= t, C2 is t < 1 and, for t < 1, the two sides of C3 differ by 2 (1 - t)(1 + t^2) > 0; so the classification gives OneDisc tau exactly for -1 < tau <= 0, in agreement with the frozen oneDisc_neg_real_iff. " +
                        "The frozen oneDisc_of_norm_le_half is not implied by this module: it has no half-plane condition and covers points with Re tau > 0, about which the classification says nothing; by the first half above, its points on the left half-plane satisfy C2 and C3."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-exact-hits"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_re_nonpos"),
                H("Hitting criterion on the closed left half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let sigma be an embedding of Q(lam) into C and y = sigma(lam), with x = Re y <= 0 and N = |y|^2. Suppose (Im y)^2 < N^2 + x N and |y|^3 + 2 N^2 + 3 x N < 2 N^3 + 2 x N^2 + 4 x^2 N + 4 x^3. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k.")),
                    Paragraph(Text(
                        "Proof. The two inequalities are C2 and C3 for tau = 1 / y, multiplied by N^2 and by N^3: Re tau = x / N, Im tau = -Im y / N and |tau| = 1 / |y|. " +
                        "The first inequality forces y != 0. Then Re tau <= 0, the classification gives OneDisc (1 / y), and the frozen mirrorStep_hits_iff_of_oneDisc gives the conclusion. " +
                        "Under Re y <= 0 and y != 0 the two inequalities together are equivalent to OneDisc (1 / y) (hand derivation, not compiled); y = 0 means lam = 0, which the frozen mirrorStep_hits_iff covers. " +
                        "So this is the whole content of mirrorStep_hits_iff_of_oneDisc on the left half-plane, written as two polynomial inequalities without iterates."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the nesting lemma carries the defect recurrence d_{k+1} = tau d_k and the margin inequality; the classification carries the three families of weights and their identities (the two differences of families A and C and the factorisation of family B); the hitting criterion is the translation tau = 1 / y.")))));
}
