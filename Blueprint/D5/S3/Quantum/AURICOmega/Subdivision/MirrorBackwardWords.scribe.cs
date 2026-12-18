using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorBackwardWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A word of corner and central steps acts on pairs of polynomials over a semiring by (P, Q) -> (X P + Q, Q) for a corner step and (P, Q) -> (Q, Q + 2 P) for a central step, the head acting last; write (P_l, Q_l) for the image of (P, Q) under the word l. Over any field F with w in F, if Q_l'(w) != 0 for every proper suffix l' of l, the backward reading of l at w from 2 P(w) / Q(w) is 2 P_l(w) / Q_l(w). Over an ordered field, Q(w) != 0, P(w) / Q(w) >= 0 and a word with w >= 0 or without corner steps give Q_l(w) / Q(w) >= 1 and P_l(w) / Q_l(w) >= 0. For real lam, x >= 0, a real start t and n steps of the mirror-line reading, t = back(lam^(-1), x, l) for an admissible word l of length n (lam > 0 or no corner step) implies that the n-th point of the orbit of t is x, and the converse holds when x != 0 or lam != 0. Over an ordered field, for rho >= 0 and two words of equal length, each with w > 0 or without corner steps, the readings at w from rho are equal exactly when the words are equal, or rho = 0 and the words agree after dropping their last letters.",
        H("Backward words on the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam of MirrorLineAddress sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "The backward reading back w rho l of MirrorEvenBlocks reads a list l of booleans from its last letter to its first, starting at rho: the letter true is the inverse corner step u -> 2 + w u, the letter false the inverse central step u -> 2 / (1 + u), and the head of the list is the first forward step. " +
                "Write mu = lam^(-1) and c(s) = 2 / (1 + s). Lean's conventions are used throughout: 0^(-1) = 0, so mu = 0 for lam = 0, and a / 0 = 0. " +
                "Call a word admissible for lam when lam > 0 or the word has no corner step; at a point w of an ordered field, call it admissible at w when w > 0 or it has no corner step.")),
            Paragraph(Text(
                "The question. Which real starts reach a given point after a given number of steps of mirrorStep lam? " +
                "The frozen public results of this directory answer it for rational starts under hypotheses on the multiplier (for example mirrorStep_hits_iff of MirrorLineAddress for lam <= 0), show that the trivial list is incomplete for some families of multipliers, or derive membership in a given set that is closed under both inverse maps (mem_of_reflTransGen and mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc). " +
                "None of them states which backward readings actually flow back to the end point, nor that the starts reaching it are exactly these readings, nor gives the readings an arithmetic form valid for every multiplier, nor compares the readings of two words. " +
                "This module states that the starts reaching x >= 0 after n steps are exactly the backward readings of the admissible words of length n; that these readings are 2 P_l(mu) / Q_l(mu) for a pair of polynomials (P_l, Q_l) obtained from a seed by two matrices that do not depend on lam, where along admissible words the denominator divided by the seed denominator is at least 1 and the ratio P_l / Q_l is nonnegative; and that two admissible words of the same length have equal readings exactly when they are equal, or the end point is 0 and they differ at most in their last letter.")),
            Describe.Lean(
                DescribeId.Create("mirror-backward-pair"),
                DeclarationHandle.Create(Module + "backPair"),
                H("Words acting on polynomial pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "For a semiring R, backPair l (P, Q) lets the word l act on a pair of polynomials over R, the head acting last as in back: the empty word fixes the pair, a corner step sends (P, Q) to (X P + Q, Q) and a central step sends (P, Q) to (Q, Q + 2 P). " +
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
                    "Let R be a commutative semiring, F a field, R -> F an algebra map, w in F, P, Q polynomials over R and l a word. " +
                    "If Q_l'(w) != 0 for every proper suffix l' of l, then back w (2 P(w) / Q(w)) l = 2 P_l(w) / Q_l(w). " +
                    "The hypothesis does not concern l itself, and for the empty word it is empty; division by 0 gives 0 on both sides.")),
                    Paragraph(Text(
                    "Proof. Induction on l. For the empty word both sides are the same expression. For b :: l1 the tail l1 is a proper suffix of b :: l1 and every proper suffix of l1 is one of b :: l1, so the induction hypothesis applies and q = Q_l1(w) != 0; with p = P_l1(w) the tail reads 2 p / q. " +
                    "Corner step: the new pair takes the values (w p + q, q), and 2 + w (2 p / q) = 2 (w p + q) / q because q != 0. " +
                    "Central step: the new pair takes the values (q, q + 2 p); 1 + 2 p / q = (q + 2 p) / q because q != 0, and 2 / ((q + 2 p) / q) = 2 q / (q + 2 p) holds without any condition, also when q + 2 p = 0, where both sides are 0. " +
                    "This last step is why the hypothesis concerns the proper suffixes only. The argument works in every characteristic.")),
                    Paragraph(Text(
                    "The hypothesis (exact computations with rational numbers and the convention a / 0 = 0, not compiled in this repository). " +
                    "Over the rationals with w = 1, (P, Q) = (-1, 2) and l = [false], the denominator Q_l(1) = 2 + 2 * (-1) is 0 and both sides are 0, so the identity holds although the denominator of the whole word vanishes. " +
                    "For the same w, P, Q and l = [true, false] the proper suffix [false] has denominator 0, the reading is 2 + 1 * 0 = 2 and the right side is 0, so the hypothesis cannot be dropped. " +
                    "It is not necessary pointwise: the convention on division by zero makes the identity hold at some points where the hypothesis fails, for example at w = -1 with P = Q = 0 and l = [true, true], where the seed denominator is 0, the reading is 2 + (-1) (2 + (-1) * 0) = 0 and the right side is 0.")),
                    Paragraph(Text(
                    "The carrier. The identity holds over every field, including characteristic 2, where every reading from the seed 2 P(w) / Q(w) = 0 is 0 and so is the right side. The coefficients only need a commutative semiring: with R the natural numbers the images of the seeds (1, 1) and (1, 2) lie in the polynomials over the natural numbers, so the nonnegativity of their coefficients is a fact about their type. " +
                    "The field F cannot be replaced by a weaker structure, since the frozen definition of back requires a field.")),
                    Paragraph(Text(
                    "Two forms that are not stated (hand derivations, not compiled in this repository). " +
                    "First, the multiplicative form back w rho l * Q_l(w) = 2 P_l(w) under the seed condition rho Q(w) = 2 P(w) differs from the theorem only at points where the convention on division by zero acts: when the head of the word is a central step acting at the reading -1 it fails while the theorem holds, and for the empty word with Q(w) = 0 it holds while the seed form of the theorem carries no information; it is not stated separately. " +
                    "Second, by an induction over the suffixes with the theorem, Q_(false :: l')(w) = Q_l'(w) (1 + back w (2 P(w) / Q(w)) l') when Q_l'(w) != 0, so for a nonempty word the hypothesis is equivalent to: Q(w) != 0, and no central step of the word other than its head acts at the reading -1. This is a restatement of the same hypothesis and is not stated.")),
                    Paragraph(Text(
                    "The factor 2 of the right side cannot be replaced by 1: at the empty word with P = Q = 1 the reading is 2 and the right side would be 1. " +
                    "This is compiled in the registration of this theorem in the Reg file of this module, over the rationals with w = 0 (Factor.rejected_law). " +
                    "That registration reads the occurrence of the factor 2 on the right side; the factor 2 of the seed 2 P(w) / Q(w) on the left side is a second occurrence of the same term and is not read."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-backward-pair-sign"),
                DeclarationHandle.Create(Module + "one_le_aeval_backPair_div_and_nonneg"),
                H("Growing denominators and nonnegative ratios"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "Let R be a commutative semiring, F a field with a linear order making it a strictly ordered ring, R -> F an algebra map, w in F, P, Q polynomials over R and l a word. " +
                    "Assume that w >= 0 or l has no corner step, that Q(w) != 0 and that P(w) / Q(w) >= 0. Then Q_l(w) / Q(w) >= 1 and P_l(w) / Q_l(w) >= 0: the image denominator divided by the seed denominator is at least 1, and the image ratio is nonnegative.")),
                    Paragraph(Text(
                    "Proof. Induction on l, carrying both conclusions; for the empty word the first is Q(w) / Q(w) = 1 and the second is the hypothesis. For b :: l the tail satisfies the hypothesis on the word again; let p, q be the values at w of the pair of the tail, with q / Q(w) >= 1, hence q != 0 (for q = 0 the quotient would be 0), and r = p / q >= 0. " +
                    "Corner step: then w >= 0, the new pair takes the values (w p + q, q), the denominator q is unchanged and the new ratio is w r + 1 >= 1. " +
                    "Central step: the new pair takes the values (q, q + 2 p); q + 2 p = q (1 + 2 r) with 1 + 2 r >= 1, so (q + 2 p) / Q(w) = (q / Q(w)) (1 + 2 r) >= 1, and the new ratio is 1 / (1 + 2 r) > 0.")),
                    Paragraph(Text(
                    "The hypotheses (exact computations with rational numbers and the convention a / 0 = 0, not compiled in this repository, unless stated otherwise). " +
                    "Without Q(w) != 0: P = Q = 0 and the empty word give the quotient 0 / 0 = 0 < 1. " +
                    "Without P(w) / Q(w) >= 0: w = 1, (P, Q) = (-1, 2) and l = [false] give Q_l(1) = 2 + 2 * (-1) = 0, so the quotient is 0 / 2 = 0 < 1. " +
                    "Without w >= 0 or no corner step: w = -1, (P, Q) = (3, 2) and l = [true, false, true] give the pairs (-1, 2), (2, 0) and (-2, 0), so Q_l(-1) = 0 and the quotient is 0 < 1. " +
                    "For w < 0 and words with a corner step the conclusion fails in some cases of an exact enumeration and holds in the others; the condition is not necessary word by word: for w = -1/2 and l = [true, false] both conclusions hold for every nonnegative seed ratio r, since the central step multiplies the denominator by 1 + 2 r >= 1 and gives a ratio s in (0, 1], and the corner step keeps the denominator and gives the ratio 1 - s / 2 >= 1/2 (hand derivation). No clean boundary for w < 0 is stated. " +
                    "The bound 0 of the hypothesis P(w) / Q(w) >= 0 cannot be replaced by -1: at w = 1 the seed (-1, 2) has ratio -1/2 >= -1, and l = [false] gives the denominator 0, so the quotient 0 / 2 = 0 is below 1. This is compiled in the registration of this theorem in the Reg file of this module, over the rationals (Bound.rejected_law). " +
                    "That registration reads the bound 0 of the hypothesis on the seed ratio; the 0 of w >= 0, of Q(w) != 0 and of the second conclusion are other occurrences of the same term and are not read.")),
                    Paragraph(Text(
                    "The first conclusion. The constant 1 is exact: the empty word and the words with corner steps only give the quotient 1, and l = [false] gives 1 + 2 r for the seed ratio r = P(w) / Q(w), so as the seed varies the quotient takes every value in [1, infinity). " +
                    "Equality holds exactly when the word has no central step, or the seed ratio is 0 and the only central step of the word is the one applied first, that is its last letter (hand derivation). " +
                    "The bound gives Q_l(w) != 0, since Q_l(w) = 0 would make the quotient 0, and that Q_l(w) has the sign of Q(w), that is Q(w) Q_l(w) > 0; both are compiled in a draft outside this repository from the public theorems of this module. " +
                    "It is not an instance of back_eq_backPair or of the statement that Q_l(w) != 0 and P_l(w) / Q_l(w) >= 0: those concern ratios only, while the bound needs the induction over the central steps. " +
                    "The exact value is Q_l(w) = Q(w) times the product of 1 + s over the central steps of the word, s being the reading of the tail on which the step acts; it holds under the hypothesis of back_eq_backPair (hand derivation, not compiled in this repository). It is not stated: stating it needs a product defined by recursion on the word, and nothing on the proof path of this module consumes it.")),
                    Paragraph(Text(
                    "The second conclusion. On a single word the ratio is located by back_eq_backPair: it is half the reading. " +
                    "Letter by letter, the ratio of a nonempty word is at least 1 when the head is a corner step and lies in (0, 1] when it is a central step; these ranges follow from back_eq_backPair, this theorem on the tail and one unfolding of back, and are not stated (hand derivation, not compiled in this repository). " +
                    "That the ratio of a nonempty word is positive follows from this theorem on the tail and one unfolding of backPair, and is compiled in a draft outside this repository from the public theorems of this module."))),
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
                    "Proof. Two facts on readings come from the private lemmas back_nonneg_of_admissible and back_cons_pos of this module, which are stated over any ordered field for a start rho >= 0 and a word with w >= 0 or without corner step, and are applied here at w = mu (lam > 0 gives mu >= 0). " +
                    "Readings of such words are nonnegative (back_nonneg_of_admissible): with R = F, P the constant rho / 2 and Q = 1, one_le_aeval_backPair_div_and_nonneg applied to every suffix of the word gives a denominator at least 1, hence nonzero, which is the hypothesis of back_eq_backPair, and a nonnegative ratio, and back_eq_backPair writes the reading as twice that ratio. " +
                    "The reading of a nonempty such word is positive (back_cons_pos): a corner step reads 2 + w s >= 2 with w >= 0, a central step reads 2 / (1 + s) > 0, for the reading s >= 0 of the tail. " +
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
                    "For lam < 0 an inadmissible corner step reading 2 + mu s from s >= 0 flows back to s exactly when s = 0 or s = -1 - 2 lam, and there it equals the central reading 2 / (1 + s); so admitting such words would not add starts (hand derivation, checked exactly at lam in {-1, -3/2, -1/4, 0}; the point 2 + mu s is at most 2, and 2 + mu s = 2 / (1 + s) reduces to s (s + 1 + 2 lam) = 0). " +
                    "The argument mu = lam^(-1) of back cannot be replaced by lam: at lam = 2, x = 1, l = [true], n = 1 the reading would be 2 + 2 * 1 = 4 and mirrorStep 2 4 = 4 != 1. " +
                    "This is compiled in the registration of this theorem in the Reg file of this module (Multiplier.rejected_law). " +
                    "That registration reads the occurrence of mu in the first implication; the occurrence of mu in the second implication is the same term and is not selected by the registration, although its law replaces both occurrences by the reading.")),
                    Paragraph(Text(
                    "Direct consequences (they are not declarations of this module). " +
                    "First, the root criterion. With R = the integers and the seed (1, 1) for the target 2: for all real lam, t and natural n, (mirrorStep lam)^n t = 2 exactly when some admissible word l of length n has t Q_l(mu) = 2 P_l(mu), where (P_l, Q_l) = backPair l (1, 1) and Q_l(mu) != 0 by one_le_aeval_backPair_div_and_nonneg; this is compiled in a draft outside this repository from the public theorems of this module. " +
                    "The same holds for the target 1 with the seed (1, 2) (hand derivation, not compiled in this repository). " +
                    "For a rational start t = a / b this says that mu is a root of a Q_l - 2 b P_l, an integer polynomial that does not depend on lam, for one of countably many words l (hand derivation). " +
                    "Second, for lam < 0, or lam = 0 and x > 0, the admissible words have no corner step, so the real starts that reach x >= 0 after exactly n steps are exactly c^n(x). This fails at (x, lam) = (0, 0): t = 3 reaches 0 in one step while c(0) = 2; that is the point excluded by the second implication. " +
                    "For the end points 1 and 2 it holds for every lam <= 0, which extends the branch lam <= 0 of the frozen mirrorStep_hits_iff of MirrorLineAddress from rational starts to real starts, with the exact number of steps (hand derivation, not compiled in this repository). " +
                    "Third, the flow-back along the word false^j ++ true^k: for lam > 0, x >= 0 and natural j, k, the start c^j(h^k(x)) with h(s) = mu s + 2 reaches x after k + j steps; this is the first implication on that word, compiled in a draft outside this repository."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-backward-equal-readings"),
                DeclarationHandle.Create(Module + "back_eq_back_iff"),
                H("Equal readings of two words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                    "Let F be a field with a linear order making it a strictly ordered ring, w, rho in F with rho >= 0, and l, l' two words of the same length, each admissible at w (w > 0 or no corner step). " +
                    "Then back w rho l = back w rho l' exactly when l = l', or rho = 0 and l, l' agree after dropping their last letters.")),
                    Paragraph(Text(
                    "Proof. Two facts on readings, for rho >= 0 and a word admissible at w, come from the same private lemmas as in the proof of mirrorStep_iterate_eq_back (w > 0 gives w >= 0). (i) The reading is nonnegative (back_nonneg_of_admissible). (ii) The reading of a nonempty word is positive (back_cons_pos: a corner step reads 2 + w s >= 2, a central step 2 / (1 + s) > 0), so a reading is 0 only for the empty word with rho = 0. " +
                    "If: for rho = 0 the words are both empty or are m ++ [b] and m ++ [b'], and back w 0 [b] = 2 for both letters (2 + w * 0 = 2 and 2 / (1 + 0) = 2); an induction on m finishes. " +
                    "Only if: induction on l for all l'. For l = b :: m and l' = b' :: m' let s, s' >= 0 be the readings of the tails. Two corner steps give 2 + w s = 2 + w s' with w > 0, two central steps give 2 / (1 + s) = 2 / (1 + s'); either way s = s', and the induction hypothesis on the tails gives the conclusion (when the tails are nonempty, dropping the last letter of b :: m gives b followed by m without its last letter). " +
                    "A corner step against a central step gives 2 + w s >= 2 >= 2 / (1 + s'), so w s = 0 and s' = 0, hence s = 0, both tails are empty by (ii) and rho = 0: the second branch.")),
                    Paragraph(Text(
                    "The hypotheses (exact computations with rational numbers and the convention a / 0 = 0, not compiled in this repository, unless stated otherwise). " +
                    "Equal lengths: at w = 1 and rho = 1, back 1 1 [false] = 1 = back 1 1 [], since 1 is a fixed point of the inverse central step; at periodic points words of different lengths can read the same, and no clean condition is stated. " +
                    "Admissibility: at w = 0 and rho = 1 the words [true, true] and [true, false] both read 2; at w = -1 and rho = 1 the words [true] and [false] both read 1. " +
                    "rho >= 0: for negative rho no clean boundary is stated. At rho = -1 and w = 2 the words [true] and [false] both read 0 (2 + 2 * (-1) = 0 and 2 / (1 + (-1)) = 2 / 0 = 0), while they differ and rho != 0. " +
                    "The bound 0 of rho >= 0 cannot be replaced by -1, also away from the convention on division by zero: at rho = -7/8 and w = 4 the tail [true] reads 2 + 4 * (-7/8) = -3/2, and the words [true, true] and [false, true] both read -4 (2 + 4 * (-3/2) and 2 / (1 - 3/2)), while they differ, they still differ after dropping their last letters, and rho != 0. This is compiled in the registration of this theorem in the Reg file of this module, over the rationals (Start.rejected_law). " +
                    "That registration reads the bound 0 of the hypothesis rho >= 0; the 0 of w > 0 in the two admissibility hypotheses and the 0 of rho = 0 on the right side are other occurrences of the same term and are not read. " +
                    "The second branch cannot be dropped: at rho = 0 and w = 1 the words [true] and [false] both read 2.")),
                    Paragraph(Text(
                    "Together with mirrorStep_iterate_eq_back (hand derivation, not a declaration of this module, unless stated otherwise). " +
                    "For x > 0 the starts that reach x after exactly n steps correspond one to one to the admissible words of length n: there are exactly 2^n of them for lam > 0 and exactly one for lam <= 0. " +
                    "The word given by the second implication of mirrorStep_iterate_eq_back is unique: for every real lam, x > 0 and natural n, this follows from the two theorems and is compiled in a draft outside this repository from the public theorems of this module. " +
                    "It is the word of the orbit, whose i-th letter records whether the i-th point of the orbit lies above 2: this needs in addition that the word of the orbit is admissible and reads the start, which is not a declaration of this module (hand derivation, not compiled in this repository). " +
                    "For x = 0 and lam > 0 the correspondence is two to one, since the last letter does not change the reading, and for n >= 1 there are exactly 2^(n-1) starts."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "How the statements depend on each other. The end point of mirrorStep_iterate_eq_back is any nonnegative real; back_eq_backPair, one_le_aeval_backPair_div_and_nonneg and back_eq_back_iff do not involve mirrorStep, and w need not be the inverse of a multiplier. " +
                "mirrorStep_iterate_eq_back and back_eq_back_iff take the nonnegativity of readings from back_eq_backPair and one_le_aeval_backPair_div_and_nonneg, through the private lemma back_nonneg_of_admissible. Neither of these two theorems implies the other: back_eq_backPair has no sign condition and one_le_aeval_backPair_div_and_nonneg says nothing about readings. " +
                "Their composition, with one_le_aeval_backPair_div_and_nonneg applied on every suffix of the word, gives under the hypotheses of one_le_aeval_backPair_div_and_nonneg the nonzero denominator, the nonnegative ratio and the identity of back_eq_backPair together; this is compiled, for a commutative ring of coefficients, in a draft outside this repository from the public theorems of this module.")),
            Paragraph(Text(
                "Properties of the explicit pairs. The pairs backPair l (1, 1) and backPair l (1, 2) are the pairs of the targets 2 and 1. The following properties hold along an induction on the word that does not involve mirrorStep; none of them is declared, because nothing in this module consumes it, and a statement that needs one of them declares it with its consumer. " +
                "Constant terms (exact computation, not compiled in this repository): a corner step sends the constant terms (p, q) to (q, q) and a central step to (q, q + 2 p). For the seed (1, 1) both constant terms stay odd, and for l = false^m ++ l' with l' empty or starting with a corner step, the ratio 2 p / q of the constant terms is c^m(2), the m-th point of the trivial list 2, 2/3, 6/5, ... of MirrorLineAddress. " +
                "For the seed (1, 2), let a be the number of central steps applied before the first corner step, that is the central steps at the end of the word: a word without corner step gives the constant terms (2^a, 2^(a+1)), and once a corner step has acted both constant terms are 2^(a+1) times an odd number. " +
                "Coefficients and degrees (hand derivation, not compiled in this repository): all coefficients are nonnegative; a corner step raises the degree by at most one and a central step does not raise it, so the degrees of P_l and Q_l plus the number m of leading central steps of l are at most the length of l; for a word without corner step both degrees are 0 and m is the length. " +
                "Two exact multiplicative quantities (hand derivation, not compiled in this repository): (P_l + Q_l)(2) = 2^|l| (P + Q)(2) and (2 P_l - Q_l)(-1) = (-1)^|l| (2 P - Q)(-1). " +
                "They come from common left eigenvectors of the two step matrices: the central matrix has the left eigenvectors (1, 1) with eigenvalue 2 and (2, -1) with eigenvalue -1 only, and the corner matrix keeps them with the same eigenvalues exactly at X = 2 and X = -1 respectively; so these are the only linear forms, at some evaluation point, that both steps multiply by the same number (hand derivation). " +
                "Shape modulo 2 (hand derivation, not compiled in this repository): for the seed (1, 1), Q_l is 1 modulo 2 and P_l is 1 + X + ... + X^j modulo 2, where j is the number of corner steps at the head of the word, that is at the beginning of the orbit. " +
                "Positivity: Q_l(mu) > 0 for mu >= 0 or a word without corner step is an instance of one_le_aeval_backPair_div_and_nonneg, since the seed denominator is 1 or 2 and the seed ratio is nonnegative, so Q_l(mu) >= Q(mu) > 0. " +
                "The necessary condition that a start reaching 1 or 2 after n steps is h^k(1) for some k <= n, or satisfies t Q(mu) = 2 P(mu) for integer polynomials P, Q with the properties above, follows from mirrorStep_iterate_eq_back, back_eq_backPair and this induction: drop the trailing central steps of a word reaching 1; a pure corner word gives h^k(1), and for any other word the pair after its first central step, divided by 2, is such a pair (hand derivation, not compiled in this repository). There is no last condition of this kind, while the reaching set itself is described exactly by mirrorStep_iterate_eq_back.")),
            Paragraph(Text(
                "Relation to frozen declarations. MirrorEvenBlocks.back (public) is the backward reading used here; no other reading function is introduced. " +
                "MirrorEvenBlocks.back_word (private) states, for lam != 0, t = back (1 / lam) ((mirrorStep lam)^m t) (word lam t m) with the private word of the orbit; it holds for every end point, does not state that the word is admissible, and does not cover lam = 0. " +
                "The second implication of mirrorStep_iterate_eq_back gives an admissible word of the exact length and covers lam = 0 with a positive end point, and does not state that the word is the word of the orbit; neither statement implies the other, and both proofs rest on the invertibility of one step. " +
                "MirrorEvenBlocks.back_nonneg (private) states 0 <= back w rho l for real w >= 0 and rho >= 0. The private lemma back_nonneg_of_admissible of this module states 0 <= back w rho l for rho >= 0 over any ordered field, for w >= 0 or a word without corner step; it is more general, since it also covers w < 0 for words without corner step, and back_nonneg is its case over the reals with w >= 0. Its proof is the composition of back_eq_backPair and one_le_aeval_backPair_div_and_nonneg at R = F and (P, Q) = (rho / 2, 1), where the reading is twice the ratio and the ratio is nonnegative. " +
                "MirrorIntegralExceptions.corner_back and iterate_corner_back (private) are the flow-back of pure corner words, the first implication on true^k. " +
                "The corner one-step identity proved inline in the proof of mirrorStep_iterate_eq_back, mirrorStep lam (2 + mu s) = s for lam > 0 and s >= 0, has the same content as MirrorIntegralExceptions.corner_back, which states mirrorStep lam (hBack lam u) = u for lam > 0 and u >= 0 through the private inverse corner map hBack lam u = u / lam + 2; the two differ only in how the point is written. " +
                "MirrorConjugateDisc.h_inv_corner and c_inv_central, and MirrorIntegralExceptions.mirrorStep_of_gt and mirrorStep_of_le (private), are the one-step algebraic identities and the branch selection; the proof here has inline steps with the same content. " +
                "MirrorIntegralExceptions.address_of_key and address_of_root (public) state that specific starts reach an end point e >= 0 for lam > 0: address_of_key gives that 2 + x reaches e after j + 3 steps, one corner step, one central step and j + 1 corner steps, when x satisfies a key equation, and address_of_root gives this for the start 2 + 2 gamma / (m_N - 1) at a root lam of MirrorIntegralExceptions.M gamma rho N, together with the range (0, 1) of 2 gamma / (m_N - 1), where m_N is MirrorIntegralExceptions.mu gamma rho N, a sequence of that module and not the inverse multiplier. Their flow-back conclusions are instances of the first implication of mirrorStep_iterate_eq_back on the word true :: false :: true^(j+1), combined with the key equation, which identifies the start with the reading of that word (hand derivation, not compiled in this repository). " +
                "MirrorConjugateDisc.mem_of_reflTransGen (public) assumes lam != 0; for a set closed under both inverse maps it shows that a start chained to a point of the set by corner and central steps lies in the set, so with the set of readings it gives, for lam != 0, that such a start is the reading of some word, without the length or admissibility of the word, and without the converse. " +
                "MirrorConjugateDisc.mirrorStep_iterate_ne_of_not_mem (public) has no hypothesis on lam and concerns starts in Q(lam) and the end points 1 and 2 only; so at lam = 0 the frozen public results give this conclusion for the end points 1 and 2 only. " +
                "MirrorLineAddress.mirrorStep_hits_iff and iterate_eq_two (public) give the trivial list for rational starts under hypotheses such as lam <= 0; mirrorStep_iterate_eq_back gives real starts and the exact number of steps at lam <= 0 (second consequence above). " +
                "The other private declarations of MirrorEvenBlocks (map_back, that back commutes with field homomorphisms; back_inv, back_mono, den_ne, back_reg and back_ne_real, the disc estimates and monotonicity on even words with 0 <= rho <= 2; central_run_rat), MirrorLargeConjugate.step_corner and step_central (branch selection over Q(lam)), MirrorLineAddress.mirrorStep_pos (positivity of one step) and MirrorIntegralExceptions.hBack (the inverse corner map) have no statement in common with back_eq_backPair, one_le_aeval_backPair_div_and_nonneg or back_eq_back_iff, nor with the private lemmas back_nonneg_of_admissible and back_cons_pos, and none of them compares the readings of two words at a fixed end point.")),
            Paragraph(Text(
                "Literature. mirrorStep and back are maps defined in this repository and the statements are derived in this repository; backward orbits (preimage trees) are standard objects of arithmetic dynamics. " +
                "Adjacent literature checked: Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, whose first three pages were read, treats planar piecewise-affine maps with rational parameters and the growth rates of heights and p-adic exponents of rational orbits, and does not address the statements of this module; " +
                "the abstracts of Jones and Levy (arXiv:1603.00673), Sookdeo (arXiv:0808.2679) and Juul (arXiv:2302.11736) concern backward orbits of rational maps and do not contain the statements of this module, and their bodies were not read. " +
                "Not finding a source does not show that none exists. No novelty is claimed.")),
            Paragraph(Text(
                "Classification of the statements: back_eq_backPair carries the polynomial form of the backward readings under the nonvanishing of the denominators on proper suffixes; one_le_aeval_backPair_div_and_nonneg carries the growth of the denominator relative to the seed denominator and the nonnegativity of the ratio along admissible words; mirrorStep_iterate_eq_back carries the two one-step sections and the description of the preimages of a nonnegative point; back_eq_back_iff carries the comparison of a corner reading with a central reading. " +
                "The private lemma back_nonneg_of_admissible (nonnegative readings) consumes back_eq_backPair and one_le_aeval_backPair_div_and_nonneg, and is consumed by back_cons_pos, mirrorStep_iterate_eq_back and back_eq_back_iff; the private lemma back_cons_pos (positive readings of nonempty words) consumes back_nonneg_of_admissible and is consumed by mirrorStep_iterate_eq_back and back_eq_back_iff.")))));
}
