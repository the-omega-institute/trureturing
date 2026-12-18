using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorOneDiscTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a complex tau and h(s) = tau s + 2, translating by the fixed point p = 2 / (1 - tau) (tau != 1) conjugates h to multiplication by tau; the condition |tau| < 1 together with the one-disc condition |tau|^k < Re h^k(1) for every k >= 1 is equivalent to a finite certificate, namely a K with the instances 1 <= k < K and the tail inequality |tau|^K (1 + |1 - p|) < Re p; and the instances hold for every k from some index on exactly when |tau| < 1 or tau is a real number at least 1.",
        H("The tail of the one-disc layers"),
        Blocks(
            Paragraph(Text(
                "Let tau be a complex number and h(s) = tau s + 2. Write e_k = h^k(1), rho = |tau|, a = Re tau, b = Im tau and n = rho^2 = a^2 + b^2. " +
                "The frozen condition OneDisc tau of MirrorConjugateDisc asks rho^k < Re e_k for every k >= 1; the inequality for a given k is called the layer k. " +
                "For tau != 1 the map h has the fixed point p = 2 / (1 - tau), since tau p + 2 = p.")),
            Paragraph(Text(
                "The question. OneDisc tau is infinitely many inequalities. When is it decided by finitely many of them, and what does it force on tau? " +
                "This module answers both. For |tau| < 1, OneDisc tau is equivalent to finitely many layers together with one tail inequality at the fixed point (exists_tail_iff). " +
                "The layers hold from some index on exactly when |tau| < 1 or tau is a real number at least 1 (tail_layers_iff); so outside the open unit disc only the real points tau >= 1 satisfy OneDisc tau, and for every other point with |tau| >= 1 some layer fails beyond any given index.")),
            Paragraph(Text(
                "Literature. OneDisc is a definition of this repository, and the three statements are derived in this repository; the search covered the frozen mirror-line modules of this repository and the pinned library. " +
                "The oscillation step below is an instance of a standard fact about real second-order linear recurrences whose characteristic roots are not real: such a recurrence does not stay positive from some index on. " +
                "Positivity of second-order linear recurrences is treated in V. Halava, T. Harju, M. Hirvensalo, Positivity of second order linear recurrent sequences, Discrete Applied Mathematics 154 (2006) 447-451; " +
                "the statement used here was not checked against that paper. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-tail-semiconj"),
                DeclarationHandle.Create(Module + "semiconj_fix"),
                H("One-step conjugacy at the fixed point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau != 1 and p = 2 / (1 - tau). The translation s -> s - p semiconjugates h to the multiplication s -> tau s: h(s) - p = tau (s - p) for every complex s.")),
                    Paragraph(Text(
                        "Proof. tau s + 2 - p = tau (s - p) is equivalent to 2 = (1 - tau) p, which is the definition of p.")),
                    Paragraph(Text(
                        "Iteration. A semiconjugacy from f to g is a semiconjugacy from the k-th iterate of f to the k-th iterate of g, and the k-th iterate of s -> tau s is s -> tau^k s. " +
                        "At the start s = 1 this gives e_k - p = tau^k (1 - p) for every k. Both proofs below use the identity in this form, obtained at the place of use from this statement by Function.Semiconj.iterate_right (iteration of a semiconjugacy) and mul_left_iterate (iterate of a left multiplication) of the pinned Mathlib; no separate statement of the iterated identity is made.")),
                    Paragraph(Text(
                        "The hypothesis tau != 1 cannot be dropped: at tau = 1 the formula 2 / (1 - tau) is 2 / 0 = 0 in Lean, and the conjugacy would say s + 2 = s. " +
                        "This is compiled as the rejected reading of the registration of this theorem (at s = 0 it reads 2 = 0)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-tail-certificate"),
                DeclarationHandle.Create(Module + "exists_tail_iff"),
                H("Finite tail certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every complex tau the following are equivalent: (i) there is a natural number K such that rho^k < Re e_k for every k with 1 <= k < K, and rho^K (1 + |1 - p|) < Re p, where p = 2 / (1 - tau); " +
                        "(ii) rho < 1 and OneDisc tau.")),
                    Paragraph(Text(
                        "Reading. (i) is a finite certificate: K - 1 layers and one tail inequality, each a single real inequality in tau. " +
                        "For rho < 1 it replaces the infinitely many layers of OneDisc tau, and (ii) says that it exists whenever rho < 1 and OneDisc tau hold; the index K depends on the margin Re p - rho^K (1 + |1 - p|).")),
                    Paragraph(Text(
                        "Two estimates. Since e_k - p = tau^k (1 - p), Re e_k = Re p + Re (tau^k (1 - p)) >= Re p - rho^k |1 - p|. " +
                        "So for tau != 1 the tail inequality at k gives the layer k: rho^k = rho^k (1 + |1 - p|) - rho^k |1 - p| < Re p - rho^k |1 - p| <= Re e_k. " +
                        "The real part of p is Re p = 2 (1 - a) / |1 - tau|^2 with |1 - tau|^2 = 1 - 2 a + n; for rho < 1 it is positive, since a <= rho < 1.")),
                    Paragraph(Text(
                        "Proof that (i) gives (ii). First rho < 1: otherwise rho^K >= 1, so 1 + |1 - p| < Re p, while Re p = 1 - Re (1 - p) <= 1 + |1 - p|. " +
                        "Hence tau != 1. For k < K the layer k is part of the certificate. For k >= K, rho^k <= rho^K, so the tail inequality holds at k, and the first estimate gives the layer k.")),
                    Paragraph(Text(
                        "Proof that (ii) gives (i). Re p > 0 and rho < 1, so rho^K < Re p / (1 + |1 - p|) for some K; this is the tail inequality at K, and the layers below K are instances of OneDisc tau.")),
                    Paragraph(Text(
                        "The conjunct rho < 1 cannot be dropped from (ii). At tau = 1, OneDisc 1 holds (the frozen oneDisc_neg_real_iff at -1), while 2 / (1 - 1) = 0 in Lean and the tail inequality reads 1 * (1 + 1) < 0, so no K works; " +
                        "this is compiled as the rejected reading of the registration of this theorem. " +
                        "At tau = 2 (hand computation, not compiled): e_k = 3 * 2^k - 2 > 2^k for k >= 1, so OneDisc 2 holds, while p = -2 and the tail inequality fails for every K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-one-disc-tail-layers"),
                DeclarationHandle.Create(Module + "tail_layers_iff"),
                H("Eventual layers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every complex tau, there is N such that rho^k < Re e_k for every k >= N if and only if rho < 1, or Im tau = 0 and Re tau >= 1.")),
                    Paragraph(Text(
                        "Reading. The left side asks only for a tail of the layers, not for all of them; OneDisc tau is its case N = 1. The right side is an explicit region: the open unit disc and the real ray from 1.")),
                    Paragraph(Text(
                        "The real part of the fixed point. For rho >= 1 and tau != 1, Re p <= 1: by the formula above this is 2 (1 - a) <= 1 - 2 a + n, that is, 1 <= n.")),
                    Paragraph(Text(
                        "Oscillation lemma. If b != 0 or a < 0, then for every complex w and every natural N there is k >= N with Re (tau^k w) <= 0. " +
                        "Proof. Suppose x_k = Re (tau^k w) > 0 for every k >= N. Since tau^2 = 2 a tau - n (from tau + conj tau = 2 a and tau conj tau = n), x_{k+2} = 2 a x_{k+1} - n x_k. " +
                        "Let r_k = x_{k+1} / x_k > 0 for k >= N. Then r_{k+1} = 2 a - n / r_k = r_k - ((r_k - a)^2 + b^2) / r_k. " +
                        "There is a constant c > 0 with c <= (r - a)^2 + b^2 for every r > 0: c = a^2 when a < 0, since then r - a > -a > 0, and c = b^2 when a >= 0, since then b != 0. " +
                        "Write R = r_N. By induction on j, r_{N+j} <= R - j c / R: the bound gives 0 < r_{N+j} <= R, so the step decreases r by at least c / R. " +
                        "For j > R^2 / c the right side is negative, which contradicts r_{N+j} > 0.")),
                    Paragraph(Text(
                        "Proof from right to left. If rho < 1, the tail inequality holds at some K and then at every k >= K, and gives every layer k >= K, as in the finite certificate. " +
                        "If tau is real and tau >= 1, the frozen oneDisc_neg_real_iff (OneDisc (-t) exactly when t < 1, here t = -tau <= -1) gives OneDisc tau, so N = 1 works.")),
                    Paragraph(Text(
                        "Proof from left to right. Let the layers hold for every k >= N, and let rho >= 1; it suffices to exclude b != 0 or a < 0, since then tau is a nonnegative real number with |tau| >= 1, so tau >= 1. " +
                        "If b != 0 or a < 0, then tau != 1, and the oscillation lemma with w = 1 - p gives k >= N with Re (tau^k (1 - p)) <= 0. " +
                        "Then Re e_k = Re p + Re (tau^k (1 - p)) <= Re p <= 1 <= rho^k, so the layer k fails, a contradiction.")),
                    Paragraph(Text(
                        "Both disjuncts occur: tau = 0 satisfies only the first, tau = 2 only the second. " +
                        "The real-axis disjunct cannot be dropped: at tau = 1 every layer holds and rho < 1 fails; this is compiled as the rejected reading of the registration of this theorem. " +
                        "The first disjunct cannot be weakened to rho <= 1: the points tau = -1 and tau = i have norm 1 and no tail of layers; both are compiled as examples in the registration file of this module.")),
                    Paragraph(Text(
                        "The first failing layer has no uniform bound, so the conclusion cannot be replaced by a check of finitely many layers (exact rational computations, not compiled; the layer k fails exactly when Re e_k <= 0 or n^k >= (Re e_k)^2). " +
                        "On the unit circle the first failing layer is 4 at tau = 3/5 + (4/5) i, 16 at tau = 99/101 + (20/101) i and 158 at tau = 9999/10001 + (200/10001) i. " +
                        "At tau = 3/2 + epsilon i it is 23, 208 and 2057 for epsilon = 1/10, 1/100 and 1/1000."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Consequences (hand derivations, not compiled; no separate declarations). " +
                "(a) OneDisc tau holds if and only if tau is a real number at least 1 or a finite certificate as in (i) of exists_tail_iff exists. " +
                "Indeed, OneDisc tau is the left side of tail_layers_iff with N = 1, so rho < 1 or tau is real and at least 1; for rho < 1, exists_tail_iff gives a certificate. " +
                "Conversely a certificate gives OneDisc tau by exists_tail_iff, and a real tau >= 1 satisfies OneDisc tau by the frozen oneDisc_neg_real_iff. " +
                "(b) A non-real tau with OneDisc tau has rho < 1, by (a) and exists_tail_iff, or directly by tail_layers_iff. " +
                "For a non-real conjugate y of a multiplier and tau = 1 / y, the one-disc criterion of the frozen mirrorStep_hits_iff_of_oneDisc therefore needs |y| = 1 / rho > 1.")),
            Paragraph(Text(
                "Classification of the statements: the one-step conjugacy carries the fixed-point identity tau p + 2 = p; the finite tail certificate carries the estimate Re e_k >= Re p - rho^k |1 - p| and the bound Re p <= 1 + |1 - p|; " +
                "the eventual-layers criterion carries the oscillation lemma and the bound Re p <= 1 for rho >= 1.")))));
}
