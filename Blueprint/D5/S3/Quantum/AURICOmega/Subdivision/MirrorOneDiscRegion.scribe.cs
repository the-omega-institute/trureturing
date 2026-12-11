using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorOneDiscRegionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscRegion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With h s = tau * s + 2 the one-disc condition says that each image h^k(D) of the closed disc D of radius 1 about 1, the closed disc of radius |tau|^k about h^k(1), lies in the open right half-plane; it is equivalent, for |tau| < 1, to finitely many such checks plus a tail inequality, it holds for all tau in the closed left half-plane of norm rho exactly when rho^3 + 2 rho^2 < 2, it is decided by finitely many checks when h^m(D) lies in a convex combination of the earlier discs, and on the disc |tau + 1/2| <= 1/2 it holds exactly for tau != -1; so a conjugate y of lam with Re y <= 0 and 1 + 2|y| < 2|y|^3, or with Re y <= -1, gives the complete classification of the rational starts that reach 1 or 2.",
        H("The one-disc region: a finite certificate, the norm bound in the left half-plane, nested discs and the half-plane Re y <= -1"),
        Blocks(
            Paragraph(Text(
                "Write h(s) = tau s + 2, e_k = h^k(1) and D for the closed disc of radius 1 about 1. " +
                "The frozen condition OneDisc tau of MirrorConjugateDisc says that |tau|^k < Re e_k for every k >= 1. " +
                "Geometrically, h^k maps D onto the closed disc about e_k of radius |tau|^k, so OneDisc tau says that every image h^k(D) with k >= 1 lies in the open right half-plane. " +
                "Write C_k for the k-th inequality |tau|^k < Re e_k and M_k = Re e_k - |tau|^k for its margin. " +
                "For an embedding sigma of Q(lam) into C write y = sigma(lam). The frozen mirrorStep_hits_iff_of_oneDisc of MirrorConjugateDisc says: if Re y <= 0 and OneDisc (1 / y), then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list, that is q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k. " +
                "This module describes the set of tau where OneDisc tau holds and applies it to conjugates in the left half-plane.")),
            Paragraph(Text(
                "Labels. Every statement described below with a declaration is compiled. Examples are marked as compiled (in this module or in its registration), as exact rational computation, as hand derivation (not compiled) or as floating-point reading (not a proof). " +
                "The proofs use the frozen identity iter_sub_fix of MirrorConjugateDisc, e_k - p = tau^k (1 - p) for the fixed point p = 2 / (1 - tau) of h, and the private two-point identity h^k(s) - h^k(s') = tau^k (s - s').")),
            Paragraph(Text(
                "Literature. Fixed-point estimates for an iterated affine map are elementary. " +
                "No source stating these constants or the half-plane statement was found; not finding a source does not show that none exists. " +
                "The statements are derived in this repository. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-tail"),
                DeclarationHandle.Create(Module + "exists_tail_iff"),
                H("A finite certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex and p = 2 / (1 - tau). A finite certificate is a natural K such that C_k holds for 1 <= k < K and |tau|^K (1 + |1 - p|) < Re p. " +
                        "A finite certificate exists exactly when |tau| < 1 and OneDisc tau. " +
                        "Proof. By iter_sub_fix, Re e_k >= Re p - |tau|^k |1 - p|. From a certificate: Re p <= |p| <= 1 + |1 - p| gives |tau|^K < 1, so K >= 1 and |tau| < 1, and for k >= K the tail inequality gives C_k. Conversely, |tau| < 1 is equivalent to Re p > 1, and |tau|^K tends to 0. " +
                        "For tau = 1, where Lean reads 2 / 0 as 0, both sides are false.")),
                    Paragraph(Text(
                        "Necessity. The condition |tau| < 1 on the right cannot be dropped: for tau = 2 one has e_k = 3 * 2^k - 2 > 2^k for k >= 1, so OneDisc 2 holds, while Re p = -2 and no certificate exists. " +
                        "This example is compiled in the registration of this theorem. " +
                        "That a finite certificate yields infinitely many inequalities is the estimate above; it is not a separate statement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-imaginary"),
                DeclarationHandle.Create(Module + "oneDisc_mul_I_iff"),
                H("The imaginary axis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real rho, OneDisc (rho i) holds if and only if |rho|^3 + 2 rho^2 < 2. " +
                        "The necessity is the inequality C_3: for tau = rho i one has e_3 = tau^3 + 2 tau^2 + 2 tau + 2 with real part 2 - 2 rho^2. " +
                        "The sufficiency is the closed left half-plane case below. " +
                        "The positive root of rho^3 + 2 rho^2 = 2 is about 0.8393. " +
                        "For rho = 21/25, (21/25)^3 + 2 (21/25)^2 = 31311/15625 > 2, so OneDisc fails; for rho = 4/5 the sum is 1.792 and OneDisc holds. " +
                        "The first example is compiled in the registrations of this theorem and of the next one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-left"),
                DeclarationHandle.Create(Module + "forall_oneDisc_iff"),
                H("The norm bound in the closed left half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real rho, every tau with Re tau <= 0 and |tau| = rho satisfies OneDisc tau if and only if rho^3 + 2 rho^2 < 2. " +
                        "For rho < 0 both sides hold: the left side is vacuous, and (rho + 4/3)^2 (2/3 - rho) >= 0 gives the right side. For rho >= 0 the forward direction is the imaginary axis case at tau = rho i. " +
                        "The backward direction is a private pointwise statement: Re tau <= 0 and |tau|^3 + 2 |tau|^2 < 2 give OneDisc tau. " +
                        "In terms of the conjugate, tau = 1 / y has Re tau = Re y / |y|^2 and |tau| = 1 / |y|, so the bound reads 1 + 2 |y| < 2 |y|^3, that is |y| > 1.1915... .")),
                    Paragraph(Text(
                        "The half-plane condition cannot be dropped at this constant. " +
                        "Exact rational computation, not compiled: tau = 7/500 + (8391/10000) i has Re tau > 0 and |tau|^2 = 0.70428481, so |tau| is about 0.83922 and |tau|^3 + 2 |tau|^2 is about 1.99962 < 2; " +
                        "but Re e_3 is about 0.590645 and |tau|^3 about 0.591048, so C_3 fails and OneDisc tau fails. " +
                        "The comparison was made between Re e_3 > 0 and the squares (Re e_3)^2 and |tau|^6, which are rational."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-left-conjugate"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_left"),
                H("A conjugate in the closed left half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma an embedding of Q(lam) into C with y = sigma(lam), Re y <= 0 and 1 + 2 |y| < 2 |y|^3. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "The proof is the frozen mirrorStep_hits_iff_of_oneDisc applied to OneDisc (1 / y), which the pointwise norm bound gives.")),
                    Paragraph(Text(
                        "Necessity. The norm condition cannot be dropped: for lam = (1 + sqrt 5) / 2 the embedding with y = (1 - sqrt 5) / 2 has Re y < 0 and |y| < 1, and the start 4 goes to 2 lam = 1 + sqrt 5 and then to 2, while 4 is not on the trivial list. " +
                        "This example is compiled in the registration of this theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-nest"),
                DeclarationHandle.Create(Module + "oneDisc_iff_of_nest"),
                H("Nested discs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex, m natural and mu_0, ..., mu_(m-1) nonnegative weights with sum 1, such that |e_m - sum mu_j e_j| + |tau|^m <= sum mu_j |tau|^j. " +
                        "Geometrically, the disc h^m(D) lies in the convex combination sum mu_j h^j(D) of the earlier discs, the disc about sum mu_j e_j of radius sum mu_j |tau|^j. " +
                        "Then OneDisc tau holds if and only if C_k holds for 1 <= k < m, and also for k = m when mu_0 = 1. " +
                        "The special case mu = (1, 0, ..., 0) is h^m(D) inside D, that is |e_m - 1| + |tau|^m <= 1, with the checks C_1, ..., C_m.")),
                    Paragraph(Text(
                        "Proof. From h^k(s) - h^k(s') = tau^k (s - s') one gets e_(k+j) = e_k + tau^k (e_j - 1); since the weights sum to 1, e_(k+m) - sum mu_j e_(k+j) = tau^k (e_m - sum mu_j e_j). " +
                        "Taking real parts and the hypothesis gives the margin inequality sum mu_j M_(k+j) <= M_(k+m) for every k; this step does not use the nonnegativity of the weights. " +
                        "Then M_n > 0 by strong induction on n: for n < m it is assumed; for n > m take k = n - m >= 1; for n = m and mu_0 != 1 take k = 0, where M_0 = 0 and the remaining weights have positive sum 1 - mu_0.")),
                    Paragraph(Text(
                        "Necessity. The nonnegativity cannot be dropped: rho = 21/25, tau = rho i, m = 3 and mu = (rho^2, -rho^2, 1); the identity tau^3 = rho^2 - rho^2 tau + tau^2 gives e_3 = sum mu_j e_j, the hypothesis reduces to rho^3 <= 2 rho^2 - rho^3, C_1 and C_2 hold and mu_0 != 1, while OneDisc tau fails by the imaginary axis case. " +
                        "This example is compiled in the registration of this theorem. " +
                        "The following are hand computations, not compiled. " +
                        "The sum condition cannot be relaxed to a sum at least 1: m = 1, mu_0 = 3 and tau = -1 give |1 - 3| + 1 <= 3, the checks are vacuous, and OneDisc (-1) fails. " +
                        "Relaxing it to a sum at most 1 gives nothing new: replacing mu_0 by mu_0 + (1 - sum mu_j) keeps the hypothesis by the triangle inequality. " +
                        "The check C_m when mu_0 = 1 cannot be dropped: for m = 1 and mu = (1) the nesting hypothesis holds at tau = -1, so without the clause k = m and mu_0 = 1 the right side would be vacuous, while OneDisc (-1) fails. " +
                        "For m = 2 the clause follows from the other conditions: with mu = (1, 0) the nesting hypothesis is |tau|^2 <= -Re tau; on that disc (Im tau)^2 <= -Re tau (1 + Re tau), the second check |tau|^2 < Re e_2 is the inequality (Im tau)^2 < Re tau + 1, and it holds except at tau = -1, where the first check already fails (hand derivation). " +
                        "For m >= 3 it is not known whether the clause can be dropped. " +
                        "The nesting hypothesis cannot be dropped: tau = (21/25) i, m = 2 and mu = (1, 0) give C_1 and C_2, while C_3 fails.")),
                    Paragraph(Text(
                        "Exact relations, hand derivation with floating-point checks, not theorems of this module. Write a = Re tau, b = Im tau and n = |tau|^2. " +
                        "If tau^m = sum mu_j tau^j with nonnegative weights of sum 1, then e_m = sum mu_j e_j and the hypothesis reduces to |tau|^m <= sum mu_j |tau|^j; such relations come from x^m - sum mu_j x^j = (x - 1)(x^2 - 2a x + n) q(x). " +
                        "With q = 1 (m = 3) the weights are (n, -2a - n, 1 + 2a), nonnegative for -1/2 <= a <= 0 and n <= -2a, and the radius condition reduces to |tau| <= 1; so on the lens -1/2 <= Re tau <= 0, |tau + 1| <= 1, OneDisc tau is equivalent to C_1 and C_2. " +
                        "With q = x + c (m = 4), c = 0 when n <= -2a and c = (n + 2a) / (1 + 2a) otherwise, the weights (n c, n - c (n + 2a), -2a - n + c (1 + 2a), 1 + 2a - c) are nonnegative for -1/2 <= a <= 0 and b^2 <= 1 + 2a + 3a^2; there OneDisc tau is equivalent to C_1, C_2 and C_3 (mu_0 = 1 only at tau = +-i, where C_3 fails). On the imaginary axis this is tau^4 = rho^2 + (1 - rho^2) tau^2 for 0 < rho <= 1. " +
                        "Floating-point readings: both families of weights satisfy the three hypotheses at 2 * 10^5 random points; at the 157,161 of them in the second region, OneDisc checked up to k = 400 agrees pointwise with C_2 and C_3. " +
                        "On a 161 x 161 grid, each of the 16,620 points of the closed left half-plane where C_2 and C_3 hold has a nesting certificate of order at most 4 (minimal order 2, 3 and 4 at 10,982, 5,253 and 385 points); probes at relative distance 10^-2 to 10^-5 inside the upper boundary of that set, at 28 values of a, all have a certificate of order 4. " +
                        "The two exact families do not cover the whole set (for example a = -0.3 with n between 0.76 and 0.79); there the certificates use the margin of the hypothesis for centres that do not coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-small"),
                DeclarationHandle.Create(Module + "oneDisc_iff_ne_of_normSq_le"),
                H("The disc |tau + 1/2| <= 1/2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex with |tau|^2 <= -Re tau, that is |tau + 1/2| <= 1/2. Then OneDisc tau holds if and only if tau != -1. " +
                        "The proof is the nesting statement with m = 2 and mu = (1, 0): e_2 - 1 = (tau + 1)^2, so h^2(D) inside D reads |tau + 1|^2 + |tau|^2 <= 1, which is the hypothesis. " +
                        "With a = Re tau and b = Im tau the hypothesis gives -1 <= a <= 0 and b^2 <= (1 + a) - (1 + a)^2; C_1 is |tau| < a + 2 and C_2 is b^2 < 1 + a, and both hold for a > -1, while a = -1 forces tau = -1. " +
                        "At tau = -1, which lies in the disc, C_1 reads 1 < 1 and OneDisc fails.")),
                    Paragraph(Text(
                        "The disc cannot be enlarged to |tau|^2 <= -c Re tau with c > 1: that set contains the real point tau = -c < -1, where OneDisc fails by the frozen oneDisc_neg_real_iff (hand derivation from that compiled statement). " +
                        "Outside the disc the equivalence fails: tau = (21/25) i is not -1, has Re tau = 0 and OneDisc fails. This example is compiled in the registration of this theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-far-left"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_re_le_neg_one"),
                H("The half-plane Re y <= -1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma an embedding of Q(lam) into C with y = sigma(lam) and Re y <= -1. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "No condition on |y| or on lam is needed. " +
                        "For y != -1 and tau = 1 / y, |tau|^2 = 1 / |y|^2 and Re tau = Re y / |y|^2, so |tau|^2 <= -Re tau is exactly Re y <= -1, and tau != -1; the disc statement gives OneDisc (1 / y) and the frozen mirrorStep_hits_iff_of_oneDisc applies. " +
                        "In the corner case y = -1 the embedding is injective, so lam = -1 <= 0 and the frozen mirrorStep_hits_iff of MirrorLineAddress applies. " +
                        "The statement contains the case of a real conjugate y < -1.")),
                    Paragraph(Text(
                        "The hypotheses of this statement and of the closed left half-plane statement are not comparable: y = -1 + i/10 satisfies only Re y <= -1 (|y| is about 1.005, below 1.1915), and y = (6/5) i satisfies only Re y <= 0 with 1 + 2 |y| < 2 |y|^3 (3.4 < 3.456).")),
                    Paragraph(Text(
                        "The constant -1 is optimal (hand derivation, not compiled). For a rational P > 0 let lam = (P + sqrt(P^2 + 4P)) / 2, the positive root of x^2 - P x - P, and q = 2 + 2/P. " +
                        "Then lam (q - 2) = 2 lam / P > 2 and lam (2 lam / P - 2) = 2, so q reaches 2 in two corner steps, and q > 2 is not on the trivial list. " +
                        "The other root y = (P - sqrt(P^2 + 4P)) / 2 lies in (-1, 0) and tends to -1 as P grows; for a positive integer P the polynomial is irreducible and y is a conjugate of lam. " +
                        "So for every c > -1 the condition Re y <= c does not give the trivial list. P = 1 is the golden ratio with the start 4; P = 2 is lam = 1 + sqrt 3, y = 1 - sqrt 3, about -0.732, with 3 -> 1 + sqrt 3 -> 2. " +
                        "The instance P = 2, with the bound -7/10, is compiled in the registration of this theorem; the family is not."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Symmetry. OneDisc (conj tau) holds if and only if OneDisc tau holds, since s -> tau s + 2 commutes with conjugating tau and s because 1 and 2 are real, and conjugation keeps norms and real parts (hand derivation, not compiled). " +
                "So the region where OneDisc holds is symmetric about the real axis.")),
            Paragraph(Text(
                "The exact region, a floating-point reading and not a statement of this module. " +
                "On the grid [-1.2, 0] x [0, 1.2] of 1,442,401 points, the set where C_2 and C_3 both hold (644,943 points) coincides with the set where C_k holds for every k <= 400; the smallest margin for k >= 4 inside that set is 1.6 * 10^-4, at tau about -0.999 + 0.031 i with k = 4.")),
            Paragraph(Text(
                "Relation to the frozen sufficient conditions of MirrorConjugateDisc. oneDisc_neg_real_iff decides the real axis: OneDisc (-a) holds exactly when a < 1. " +
                "On the segment -1 <= tau <= 0 this is also the disc statement, which extends it to the whole disc |tau + 1/2| <= 1/2. " +
                "oneDisc_of_norm_le_half gives OneDisc tau for |tau| <= 1/2 in every direction; in the closed left half-plane the norm bound of this module raises 1/2 to the root 0.8393 of rho^3 + 2 rho^2 = 2, and the rational example above shows that this bound does not extend to the right half-plane.")),
            Paragraph(Text(
                "Reading on the face. This is a consequence, not a separate declaration: for 0 < lam, the conclusion of the left half-plane statement or of the half-plane Re y <= -1 statement plugged into the frozen face_hits_iff_of_mirror_hits_iff of MirrorLineAddress gives the classification of the starts P among (a, b, b), (b, a, b), (b, b, a) with a / b rational under faceStep (1 / lam).")),
            Paragraph(Text(
                "Classification of the statements: the certificate carries the fixed-point estimate; the imaginary axis case carries the check C_3; the left half-plane bound carries a private pointwise estimate in the closed left half-plane; the nesting statement carries the margin inequality and the induction; the disc statement and the two statements on conjugates apply these to the frozen criterion.")))));
}
