using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorBackwardWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A word of corner and central steps acts on pairs of polynomials by (P, Q) -> (X P + Q, Q) for a corner step and (P, Q) -> (Q, Q + 2 P) for a central step, the head acting last. Over an ordered field F with w in F, for polynomials P, Q over a ring R with Q(w) != 0 and P(w) / Q(w) >= 0 and a word with w >= 0 or without corner steps, the image pair (P_l, Q_l) has Q_l(w) != 0, P_l(w) / Q_l(w) >= 0, and the backward reading of the word at w from 2 P(w) / Q(w) is 2 P_l(w) / Q_l(w). For real lam, x >= 0, a real start t and n steps of the mirror-line reading, t = back(lam^(-1), x, l) for an admissible word l of length n (lam > 0 or no corner step) implies that the n-th point of the orbit of t is x, and the converse holds when x != 0 or lam != 0.",
        H("Backward words on the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam of MirrorLineAddress sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "The backward reading back w rho l of MirrorEvenBlocks reads a list l of booleans from its last letter to its first, starting at rho: the letter true is the inverse corner step u -> 2 + w u, the letter false the inverse central step u -> 2 / (1 + u), and the head of the list is the first forward step. " +
                "Write mu = lam^(-1) and c(s) = 2 / (1 + s). Lean's conventions are used throughout: 0^(-1) = 0, so mu = 0 for lam = 0, and a / 0 = 0. " +
                "Call a word admissible for lam when lam > 0 or the word has no corner step.")),
            Paragraph(Text(
                "The question. Which real starts reach a given point after a given number of steps of mirrorStep lam? " +
                "The frozen public results of this directory answer it for rational starts under hypotheses on the multiplier (for example mirrorStep_hits_iff of MirrorLineAddress for lam <= 0), show that the trivial list is incomplete for some families of multipliers, or derive membership in a given set that is closed under both inverse maps (mem_of_reflTransGen and mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc). " +
                "None of them states which backward readings actually flow back to the end point, nor that the starts reaching it are exactly these readings, nor gives the readings an arithmetic form valid for every multiplier. " +
                "This module states both: the starts reaching x >= 0 after n steps are exactly the backward readings of the admissible words of length n, and these readings are 2 P_l(mu) / Q_l(mu) for a pair of polynomials (P_l, Q_l) obtained from a seed by two matrices that do not depend on lam.")),
            Describe.Lean(
                DescribeId.Create("mirror-backward-pair"),
                DeclarationHandle.Create(Module + "backPair"),
                H("Words acting on polynomial pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "For a commutative ring R, backPair l (P, Q) lets the word l act on a pair of polynomials over R, the head acting last as in back: the empty word fixes the pair, a corner step sends (P, Q) to (X P + Q, Q) and a central step sends (P, Q) to (Q, Q + 2 P). " +
                    "Write (P_l, Q_l) = backPair l (P, Q). The two steps are the inverse steps on the ratio 2 P / Q: at a point w, 2 (w P + Q) / Q = 2 + w (2 P / Q) and 2 Q / (Q + 2 P) = 2 / (1 + 2 P / Q)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-backward-pair-reading"),
                DeclarationHandle.Create(Module + "back_eq_backPair"),
                H("Polynomial form of the backward readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "Let R be a commutative ring, F a field with a linear order making it a strictly ordered ring, R -> F an algebra map, w in F, P, Q polynomials over R and l a word. " +
                    "Assume that w >= 0 or l has no corner step, that Q(w) != 0 and that P(w) / Q(w) >= 0. " +
                    "Then Q_l(w) != 0, P_l(w) / Q_l(w) >= 0, and back w (2 P(w) / Q(w)) l = 2 P_l(w) / Q_l(w).")),
                    Paragraph(Text(
                    "Proof. Induction on l, carrying the three conclusions; the empty word is the hypothesis. For b :: l the tail l satisfies the hypothesis on the word again. " +
                    "Let p, q be the values at w of the pair of the tail, with q != 0 and r = p / q >= 0, so the tail reads 2 p / q. " +
                    "Corner step: then w >= 0, the new pair takes the values (w p + q, q), the new ratio is w r + 1 >= 1, and 2 + w (2 p / q) = 2 (w p + q) / q. " +
                    "Central step: the new pair takes the values (q, q + 2 p); q + 2 p = q (1 + 2 r) != 0, the new ratio is 1 / (1 + 2 r) > 0, and 2 / (1 + 2 p / q) = 2 q / (q + 2 p).")),
                    Paragraph(Text(
                    "Necessity of the hypotheses (exact computations with rational numbers and the convention a / 0 = 0, not compiled in this repository). " +
                    "Without Q(w) != 0: P = Q = 0 and the empty word give Q_l(w) = 0. " +
                    "Without P(w) / Q(w) >= 0: w = 1 and (P, Q) = (-1, 2), whose ratio 2 P / Q is -1; for l = [false] one gets Q_l(1) = 0, and for l = [true, false] the reading is 2 while 2 P_l(1) / Q_l(1) = 0. " +
                    "Without w >= 0 or no corner step: w = -1, (P, Q) = (3, 2), whose ratio 2 P / Q is 3, and l = [true, false, true] give the reading 2 and Q_l(-1) = 0.")),
                    Paragraph(Text(
                    "The factor 2 of the right side cannot be replaced by 1: at the empty word with P = Q = 1 the reading is 2 and the right side would be 1. " +
                    "This is compiled in the registration of this theorem in the Reg file of this module, over the rationals with w = 0 (Factor.rejected_law). " +
                    "That registration reads the occurrence of the factor 2 on the right side; the factor 2 of the seed 2 P(w) / Q(w) on the left side is a second occurrence of the same term and is not read.")),
                    Paragraph(Text(
                    "A generalisation that is not stated (hand derivation, not compiled in this repository). " +
                    "Over any field, if rho Q(w) = 2 P(w) and no central step of the word is applied at the value -1, then back w rho l * Q_l(w) = 2 P_l(w) for every word l: a corner step multiplies the identity by w and adds 2 Q(w), and and a central step at a value u != -1 reads 2 / (1 + u) while (Q + 2 P)(w) = (1 + u) Q(w), so 2 / (1 + u) * (Q + 2 P)(w) = 2 Q(w). " +
                    "The sign hypotheses of the theorem are a case in which no central step is applied at -1, and they are the case in which the readings are related to mirrorStep by the next theorem; the conclusions Q_l(w) != 0 and P_l(w) / Q_l(w) >= 0 make the theorem applicable again to longer words built on l. " +
                    "The purely algebraic form has no consumer in this module and is not stated."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-backward-reaching"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_eq_back"),
                H("The reaching starts are the admissible readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "Let lam and x be real with x >= 0, t real and n natural. " +
                    "First implication: if t = back mu x l for an admissible word l of length n, then (mirrorStep lam)^n t = x. " +
                    "Second implication: if x != 0 or lam != 0, and (mirrorStep lam)^n t = x, then t = back mu x l for an admissible word l of length n. " +
                    "With the conventions mu = 0 for lam = 0 and a / 0 = 0 both implications hold as stated, including at lam = 0: there the admissible words have no corner step.")),
                    Paragraph(Text(
                    "Proof. Readings of admissible words are nonnegative: this is the second conclusion of back_eq_backPair with R = F = the reals, w = mu, P the constant x / 2 and Q = 1, where 2 P(mu) / Q(mu) = x and the admissibility of l gives mu >= 0 or no corner step; no separate lemma is declared for it. " +
                    "The reading of a nonempty admissible word is positive: a corner step reads 2 + mu s >= 2 with mu > 0, a central step reads 2 / (1 + s) > 0, for the reading s >= 0 of the tail. " +
                    "For s >= 0 three one-step facts are proved inside the proof. (1) If lam > 0 then mirrorStep lam (2 + mu s) = s: for s > 0 the point is above 2 and the corner step gives lam mu s = s; for s = 0 the point is 2 and the central step gives 2 / 2 - 1 = 0. " +
                    "(2) mirrorStep lam (2 / (1 + s)) = s: the point lies in (0, 2] and the central step gives (1 + s) - 1. " +
                    "(3) If mirrorStep lam t = y with y > 0, or y = 0 and lam != 0, then lam > 0 and t = 2 + mu y, or t = 2 / (1 + y): for t > 2, lam (t - 2) = y, and y > 0 forces lam > 0 while y = 0 with lam != 0 forces t = 2, which is excluded; for t <= 2, t = 0 would give y = -1, so 2 / t = 1 + y. " +
                    "First implication: induction on the word; the head is the first forward step, taken by (1) or (2), and the tail is the induction hypothesis. " +
                    "Second implication: induction on n for all starts. If the n-th point of the orbit of mirrorStep lam t is x, the induction hypothesis gives an admissible word l of length n with mirrorStep lam t = back mu x l = y. " +
                    "For l empty, y = x >= 0 with x != 0 or lam != 0; otherwise y > 0. Then (3) gives the head letter, a corner step only when lam > 0.")),
                    Paragraph(Text(
                    "Necessity of the hypotheses (exact computations with rational numbers and the convention a / 0 = 0, not compiled in this repository, unless stated otherwise). " +
                    "x >= 0 in the first implication: x = -2, lam = 1, l = [true] read 0, and mirrorStep 1 0 = 2 / 0 - 1 = -1 != -2. " +
                    "x >= 0 in the second implication: x = -1, lam = -1, t = 3, n = 1: mirrorStep (-1) 3 = -1, while the only admissible word of length 1 is [false], which reads 2 / 0 = 0 != 3. " +
                    "For negative x the two implications hold at some points and fail at others; for example the word [false] at x = -2 and lam = 1 reads -2, a fixed point of the central step, and flows back. No clean boundary in x < 0 is stated. " +
                    "x != 0 or lam != 0 in the second implication: x = 0, lam = 0, t = 3, n = 1: mirrorStep 0 3 = 0, while [false] reads 2 != 3. " +
                    "Within x >= 0 the point (x, lam) = (0, 0) is the only exception, since the second implication holds at every other such point; the first implication holds there as well, which is why the statement is two implications and not one equivalence under the stronger hypothesis. " +
                    "Admissibility: lam = 0, x = 1, l = [true] read 2 + 0 * 1 = 2, and mirrorStep 0 2 = 0 != 1. " +
                    "For lam < 0 an inadmissible corner step reading 2 + mu s from s >= 0 flows back to s exactly when s = 0 or s = -1 - 2 lam, and there it equals the central reading 2 / (1 + s); so admitting such words would not add starts (hand derivation, not compiled in this repository; the point 2 + mu s is at most 2, and 2 + mu s = 2 / (1 + s) reduces to s (s + 1 + 2 lam) = 0). " +
                    "The argument mu = lam^(-1) of back cannot be replaced by lam: at lam = 2, x = 1, l = [true], n = 1 the reading would be 2 + 2 * 1 = 4 and mirrorStep 2 4 = 4 != 1. " +
                    "This is compiled in the registration of this theorem in the Reg file of this module (Multiplier.rejected_law). " +
                    "That registration reads the occurrence of mu in the first implication; the occurrence of mu in the second implication is the same term and is not selected by the registration, although its law replaces both occurrences by the reading.")),
                    Paragraph(Text(
                    "Direct consequences (they are not declarations of this module). " +
                    "First, the root criterion. With R = the integers and the seed (1, 1) for the target 2: for all real lam, t and natural n, (mirrorStep lam)^n t = 2 exactly when some admissible word l of length n has t Q_l(mu) = 2 P_l(mu), where (P_l, Q_l) = backPair l (1, 1); this is compiled in a draft outside this repository from the two theorems of this module. " +
                    "The same holds for the target 1 with the seed (1, 2) (hand derivation, not compiled in this repository). " +
                    "For a rational start t = a / b this says that mu is a root of a Q_l - 2 b P_l, an integer polynomial that does not depend on lam, for one of countably many words l (hand derivation). " +
                    "Second, for lam <= 0 the admissible words have no corner step, so the reading of the only admissible word of length n is c^n(x): for x >= 0, the real starts that reach x after exactly n steps are exactly c^n(x) when lam < 0, or lam = 0 and x > 0. " +
                    "This extends the branch lam <= 0 of the frozen mirrorStep_hits_iff of MirrorLineAddress from rational starts to real starts, with the exact number of steps (hand derivation, not compiled in this repository). " +
                    "Third, the flow-back along the word false^j ++ true^k: for lam > 0, x >= 0 and natural j, k, the start c^j(h^k(x)) with h(s) = mu s + 2 reaches x after k + j steps; this is the first implication on that word, compiled in a draft outside this repository."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Properties of the explicit pairs (hand derivations, not compiled in this repository). " +
                "The pairs backPair l (1, 1) and backPair l (1, 2) are the pairs of the targets 2 and 1. The following properties hold along the same induction on the word; none of them is declared, because nothing in this delivery consumes it, and a statement that needs one of them declares it with its consumer. " +
                "Constant terms: a corner step sends the constant terms (p, q) to (q, q) and a central step to (q, q + 2 p). " +
                "For the seed (1, 1) both constant terms stay odd, and for l = false^m ++ l' with l' empty or starting with a corner step, the ratio 2 p / q of the constant terms is c^m(2), the m-th point of the trivial list 2, 2/3, 6/5, ... of MirrorLineAddress. " +
                "For the seed (1, 2), a central steps applied before any corner step give the pair (2^a, 2^(a+1)), whose ratio 2 p / q is 1; right after the first applied corner step the constant terms are (2^(a+1), 2^(a+1)), and from there they are 2^(a+1) times the constant terms obtained from (1, 1), hence 2^(a+1) times odd numbers. " +
                "Coefficients and degrees: all coefficients are nonnegative; a corner step raises the degree by at most one and a central step does not raise it, so the degrees of P_l and Q_l plus the number m of leading central steps of l are at most the length of l; for a word without corner step both degrees are 0 and m is the length. " +
                "With nonnegative coefficients and a positive constant term, Q_l(mu) > 0 for mu >= 0. " +
                "Two exact multiplicative quantities: (P_l + Q_l)(2) = 2^|l| (P + Q)(2) and (2 P_l - Q_l)(-1) = (-1)^|l| (2 P - Q)(-1). " +
                "They come from common left eigenvectors of the two step matrices: the central matrix has the left eigenvectors (1, 1) with eigenvalue 2 and (2, -1) with eigenvalue -1 only, and the corner matrix keeps them with the same eigenvalues exactly at X = 2 and X = -1 respectively; so these are the only linear forms, at some evaluation point, that both steps multiply by the same number. " +
                "Shape modulo 2: for the seed (1, 1), Q_l is 1 modulo 2 and P_l is 1 + X + ... + X^j modulo 2, where j is the number of corner steps at the head of the word, that is at the beginning of the orbit.")),
            Paragraph(Text(
                "Relation to frozen declarations. MirrorEvenBlocks.back (public) is the backward reading used here; no other reading function is introduced. " +
                "MirrorEvenBlocks.back_word (private) states, for lam != 0, t = back (1 / lam) ((mirrorStep lam)^m t) (word lam t m) with the private word of the orbit; it holds for every end point, does not state that the word is admissible, and does not cover lam = 0. " +
                "The second implication of mirrorStep_iterate_eq_back gives an admissible word of the exact length and covers lam = 0 with a positive end point, and does not state that the word is the word of the orbit; neither statement implies the other, and both proofs rest on the invertibility of one step. " +
                "MirrorEvenBlocks.back_nonneg (private) states 0 <= back w rho l for real w >= 0 and rho >= 0; it is the second conclusion of back_eq_backPair at R = F = the reals and (P, Q) = (rho / 2, 1), which also covers w < 0 for words without corner step. This module declares no lemma with that statement. " +
                "MirrorIntegralExceptions.corner_back and iterate_corner_back (private) are the flow-back of pure corner words, the first implication on true^k. " +
                "MirrorConjugateDisc.h_inv_corner and c_inv_central, and MirrorIntegralExceptions.mirrorStep_of_gt and mirrorStep_of_le (private), are the one-step algebraic identities and the branch selection; the proof here has inline steps with the same content. " +
                "MirrorConjugateDisc.mem_of_reflTransGen and mirrorStep_iterate_ne_of_not_mem (public) take a set closed under both inverse maps and show that reaching implies membership; with the set of readings they give that a start in Q(lam) reaching an end point is the reading of some word when lam != 0 or the end point is positive, without the length or admissibility of the word, and without the converse. " +
                "MirrorLineAddress.mirrorStep_hits_iff and iterate_eq_two (public) give the trivial list for rational starts under hypotheses such as lam <= 0; mirrorStep_iterate_eq_back gives real starts and the exact number of steps at lam <= 0 (second consequence above).")),
            Paragraph(Text(
                "Literature. mirrorStep and back are maps defined in this repository and the statements are derived in this repository; backward orbits (preimage trees) are standard objects of arithmetic dynamics. " +
                "Adjacent literature checked: Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, whose first three pages were read, treats planar piecewise-affine maps with rational parameters and the growth rates of heights and p-adic exponents of rational orbits, and does not address these statements; " +
                "the abstracts of Jones and Levy (arXiv:1603.00673), Sookdeo (arXiv:0808.2679) and Juul (arXiv:2302.11736) concern backward orbits of rational maps and do not contain these statements, and their bodies were not read. " +
                "Not finding a source does not show that none exists. No novelty is claimed.")),
            Paragraph(Text(
                "Classification of the statements: back_eq_backPair carries the polynomial form of the backward readings with the nonvanishing and nonnegativity that keep the induction going; mirrorStep_iterate_eq_back carries the two one-step sections and the description of the preimages of a nonnegative point, and consumes back_eq_backPair for the nonnegativity of the readings.")))));
}
