using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgePrimeFieldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a field of positive characteristic the vertices of the edge subdivision with " +
        "constant 1/2 are exactly the images of the natural numbers, with -1 excluded when 2 " +
        "!= 0.",
        H("Edge vertices at the constant 1/2 in positive characteristic"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam, with the division of Lean, so x / 0 = 0. The frozen " +
                "edgeVertex_half_iff of EdgeHalf describes the vertex set at the constant 1/2 in " +
                "every field by an existence statement. This module classifies that vertex set " +
                "in every field of positive characteristic: it is the set of images of the " +
                "natural numbers, without -1 when 2 != 0.")),
            Describe.Lean(
                DescribeId.Create("edge-half-char-p"),
                DeclarationHandle.Create(Module + "edgeVertex_half_iff_of_charP"),
                H("The vertices at the constant 1/2 in positive characteristic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic p with (hp) p != 0, and t in F. " +
                        "Then t is a vertex with constant 2^(-1) if and only if t is the image " +
                        "(n : F) of a natural number n and, if 2 != 0 in F, t != -1. Truth " +
                        "anchor: the theorem edgeVertex_half_iff_of_charP, compiled in this " +
                        "module with the axioms propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Both cases rewrite with the frozen " +
                        "edgeVertex_half_iff of EdgeHalf, which states that t is a vertex with " +
                        "constant 2^(-1) if and only if t j = 2^k - j for some natural numbers " +
                        "0 < j < 2^k, and 2 != 0 or t = 0 or t = 1. " +
                        "If 2 = 0 in F, the constant 2^(-1) is 0. Forward: the second " +
                        "condition gives t = 0 or t = 1, the images of 0 and 1. Backward: the " +
                        "image of n is 0 if n is even and 1 if n is odd, and every slope t " +
                        "satisfies the first condition with k = 2 and j = 2, since t 2 = 0 = " +
                        "2^2 - 2 in F. " +
                        "If 2 != 0 in F: since p != 0, p is prime (Mathlib's " +
                        "CharP.char_is_prime_of_pos), and ZMod.castHom gives a ring map phi " +
                        "from ZMod p to F; for z in ZMod p, phi z is the image of the natural " +
                        "number z.val. The second condition holds by its first disjunct. " +
                        "Forward: t j = 2^k - j reads (t + 1) j = 2^k, which is nonzero, so t + " +
                        "1 != 0 and j != 0 in F; then t = 2^k / j - 1 is phi of the element 2^k " +
                        "/ j - 1 of ZMod p, hence the image of the natural number representing " +
                        "it. Backward: let t = n with n + 1 != 0 in F. Take k = p and for j the " +
                        "natural number z.val representing z = 2^p / (n + 1) in ZMod p. Its " +
                        "image phi z = 2^p / (n + 1) is nonzero in F, so z != 0 and j > 0; j < p " +
                        "< 2^p; and in F, j = 2^p / (n + 1), which gives n j = 2^p - j.")),
                    Paragraph(Text(
                        "Strength and necessity. The hypotheses are the characteristic p of F " +
                        "and hp. (hp) is needed, checked in Lean outside the repository against " +
                        "this module: over the rationals, of characteristic 0, the slope 0 is " +
                        "the image of the natural number 0, and 2 != 0 and 0 != -1, so the " +
                        "right-hand side holds at 0; but 0 is not a vertex with constant 1/2, " +
                        "since t j = 2^k - j at t = 0 forces j = 2^k, against j < 2^k. In " +
                        "characteristic zero the frozen edgeVertex_half_iff gives the vertex " +
                        "set at 1/2 as the slopes 2^k / j - 1 with 0 < j < 2^k (hand " +
                        "derivation: j != 0 in characteristic zero). " +
                        "Characteristic two is included (compiled in this module, by its first " +
                        "case): there the constant 2^(-1) is 0, and every element of the prime " +
                        "field {0, 1} is a vertex; the condition t != -1 applies only when 2 != " +
                        "0, since in characteristic two the root 1 equals -1. With 2 != 0 the " +
                        "right-hand side reads: t is the image of a natural number and t != -1. " +
                        "In characteristic three 2^(-1) = -1, and the theorem gives the vertex " +
                        "set {0, 1}, the prime field without -1 = 2, in agreement with the " +
                        "constant -1 below (hand derivation from the compiled theorem).")),
                    Paragraph(Text(
                        "Change of coordinate (the two map identities checked in Lean outside " +
                        "the repository; the correspondence with dyadic points is a hand " +
                        "derivation). In the coordinate w = 1 / (t + 1), where t + 1 != 0, t + 2 " +
                        "!= 0 and 2 != 0, the right map t -> 1 + 2 t becomes w -> w / 2 and the " +
                        "left map t -> t / (t + 2) becomes w -> (w + 1) / 2; the root t = 1 " +
                        "becomes w = 1/2, so in characteristic zero the vertices correspond to " +
                        "the dyadic points j / 2^k of the open unit interval. In odd " +
                        "characteristic p the backward direction says that the dyadic fractions " +
                        "j / 2^k with 0 < j < 2^k reach every nonzero residue modulo p, since t " +
                        "+ 1 runs over the nonzero residues, and the excluded slope t = -1 " +
                        "corresponds to w = infinity.")),
                    Paragraph(Text(
                        "Relation to the Blueprint of EdgeHalf. Its paragraph Over prime fields " +
                        "records, for each of the 302 odd primes p below 2000, an exact " +
                        "computation outside the repository giving the vertex set at 1/2 in the " +
                        "field with p elements as every element except -1, together with a " +
                        "hand derivation over the field with p elements with the same residue " +
                        "choice: j the residue of 2^k / (1 + t) modulo p, which is nonzero and " +
                        "below 2^k once 2^k > p. This module turns that derivation into a " +
                        "compiled theorem and extends it to every field of positive " +
                        "characteristic, characteristic two included, with the vertex set " +
                        "given inside the prime field.")),
                    Paragraph(Text(
                        "Further forms, not stated in this module. A single statement for " +
                        "characteristic zero and odd characteristic, that under 2 != 0 the " +
                        "vertices at 2^(-1) in F are the images of the vertices at 1/2 over the " +
                        "rationals, follows from this theorem together with the frozen " +
                        "edgeVertex_half_iff (hand derivation: in odd characteristic a vertex " +
                        "(2^k - j) / j over the rationals never has image -1, since its reduced " +
                        "numerator plus denominator is a power of 2), and it does not imply this " +
                        "theorem, which also needs the residue choice and covers characteristic " +
                        "two. The analogous transfer for other rational constants is not stated " +
                        "in this module; along the lines of the derivation for the constant 1 " +
                        "below, for a constant a / b in lowest terms with the image of b nonzero " +
                        "in F, the condition hker of edgeVertex_of_specialization follows from " +
                        "Gauss's lemma in Mathlib applied to b X - a, since b lam = a in F " +
                        "(checked in Lean outside the repository). If the image of b in F is 0, " +
                        "the image of a / b is 0 and hker fails: b X and a agree at a / b but not " +
                        "at 0 (hand derivation; checked in Lean for 1/3 in the field with three " +
                        "elements). The vertex set at the constant 2 in " +
                        "the prime fields of characteristic at least 5 is beyond the arguments " +
                        "of this module.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 2^(-1) in " +
                        "EdgeVertex 2^(-1) t as the inverse of the numeral 2, with the field as " +
                        "parameter. The rejected reading puts the constant 1 in its place and " +
                        "fails in the field with three elements, of characteristic 3, at the " +
                        "slope 2: for the constant 1 the slope 2 = 1 + 1 / 1 is the right child " +
                        "of the root, while there 2 != 0 and 2 = -1, so the right-hand side " +
                        "fails (compiled in the registration of this theorem, with the field " +
                        "with three elements lifted to every universe)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The constant 1 (derivation from frozen theorems, not a declaration of this " +
                "module; checked in Lean outside the repository). In every field F the vertices " +
                "at the constant 1 are exactly the images (q : F) of the positive rationals q. " +
                "Forward: the frozen edgeVertex_iff_exists_edgePair of EdgeWordPair, with " +
                "natural-number coefficients, writes a vertex t as t Q_l(1) = P_l(1) for a word " +
                "l with Q_l(1) != 0 in F, where a = P_l(1) and b = Q_l(1) are natural numbers. " +
                "The same theorem over the rationals, with the same word, makes a / b a vertex " +
                "at 1 over the rationals, so a / b > 0 by the frozen edgeVertex_one_iff of " +
                "EdgeSubdivision. By Mathlib's Rat.cast_div_of_ne_zero, whose hypotheses are " +
                "that the denominator of a, which is 1, and the numerator of b, which is b, are " +
                "nonzero in F, the image of the rational a / b is a / b in F, which is t. " +
                "Backward: let q > 0 have numerator num and denominator den. The frozen " +
                "edgeVertex_of_specialization of EdgeSpecialization is applied with A = Z, F0 = " +
                "Q, lam0 = 1 and lam = 1, after a case split on whether den vanishes in F. If " +
                "den != 0 in F, take G = C num and H = C den: G(1) / H(1) = q is a vertex over " +
                "the rationals by edgeVertex_one_iff, and the conclusion num / den in F is the " +
                "image of q by Mathlib's Rat.cast_def. If den = 0 in F, the image of q is 0 " +
                "under the convention x / 0 = 0, and the same theorem with G = C den and H = C 1 " +
                "carries the positive rational den to its image 0 in F. Its hypotheses hold in " +
                "both cases: hlam (lam = 0 only if lam0 = 0) because 1 != 0 in F; hker (two " +
                "integer polynomials with equal values at lam0 have equal values at lam) " +
                "because the value of an integer polynomial at 1 is the image of an integer and " +
                "the map from Z to Q is injective; hGH (G(lam) != 0 or H(lam) != 0) by its " +
                "second disjunct, H(1) = den or H(1) = 1, nonzero in F. For instance 1/3 has " +
                "image 0 in ZMod 3, and 0 is a vertex at 1 there (checked in Lean outside the " +
                "repository). Consequences (hand derivations): in characteristic zero the " +
                "vertices at 1 are the positive rationals of the prime field; in " +
                "characteristic p > 0 every element of the prime field is the image of a " +
                "positive natural number, since n and n + p have the same image, so the " +
                "vertices at 1 are exactly the prime field.")),
            Paragraph(Text(
                "The constant -1 (derivation from frozen theorems, not a declaration of this " +
                "module; checked in Lean outside the repository). In every field the vertex set " +
                "at the constant -1 is {0, 1}; the frozen Blueprint of EdgeHalf records the same " +
                "set by a hand derivation from the two maps. Here it follows from the frozen " +
                "theorems of EdgeWordPair. Its edgeVertex_iff_exists_edgePair, with " +
                "coefficients in F, states that t is a vertex with constant lam exactly when " +
                "some word l has Q_l(lam) != 0 and t Q_l(lam) = P_l(lam). Its " +
                "edgePair_eval_of_add_one_eq_zero, at x = -1, gives for every word the pair of " +
                "values (1, 1), (-1, 0) or (0, -1). The second pair has Q_l(-1) = 0 and is " +
                "excluded, the first gives t = 1 and the third gives -t = 0. Conversely 1 is " +
                "the root and 0 is reached by the one-letter word of a right step, with values " +
                "(0, -1): the right map sends 1 to 1 + 1 / (-1) = 0. In characteristic two, -1 " +
                "= 1, and this agrees with the constant 1 above.")),
            Paragraph(Text(
                "Relation to the frozen modules. EdgeSubdivision provides EdgeVertex and " +
                "edgeVertex_one_iff (over the rationals, EdgeVertex 1 t holds if and only if 0 < " +
                "t). EdgeHalf provides edgeVertex_half_iff, the only frozen theorem used by the " +
                "theorem of this module. EdgeWordPair provides edgeVertex_iff_exists_edgePair " +
                "(in a field, for every constant lam, t is a vertex exactly when some word l has " +
                "Q_l(lam) != 0 and t Q_l(lam) = P_l(lam), with coefficients in any commutative " +
                "semiring with an algebra map to the field) and " +
                "edgePair_eval_of_add_one_eq_zero. EdgeSpecialization provides " +
                "edgeVertex_of_specialization: for a commutative semiring A with algebra maps " +
                "to fields F0 and F and constants lam0 in F0 and lam in F, if (hlam) lam = 0 " +
                "implies lam0 = 0, (hker) any two polynomials over A with equal values at lam0 " +
                "have equal values at lam, and (hGH) G(lam) != 0 or H(lam) != 0, then G(lam0) / " +
                "H(lam0) being a vertex at lam0 makes G(lam) / H(lam) a vertex at lam. The " +
                "theorems of EdgeWordPair and EdgeSpecialization and edgeVertex_one_iff are " +
                "used only in the derivations for the constants 1 and -1.")),
            Paragraph(Text(
                "Literature, as read by another assistant for the Blueprint of " +
                "EdgeSpecialization, to the extents recorded there and repeated in " +
                "parentheses; these works were not opened again for this module. B. Reznick, " +
                "Regularity properties of the Stern enumeration of the rationals, J. Integer " +
                "Seq. 11 (2008) Art. 08.4.1, arXiv:math/0610601 (abstract, and Section 4 in full " +
                "in text extracted from the arXiv PDF): Lemma 4.1 shows that n -> (s(n), " +
                "s(n+1)) mod d is onto the pairs (i, j) mod d with gcd(i, j, d) = 1, by lifting " +
                "a pair to a coprime pair and applying Stern's theorem that every coprime pair " +
                "occurs, and Theorem 4.7 gives equal asymptotic frequencies; its proof reaches " +
                "a pair in characteristic zero, chooses a lift and reduces, which is the " +
                "mechanism of the backward direction of the derivation for the constant 1 " +
                "above (an inference of this Blueprint, not a statement of the paper). G. " +
                "Alkauskas and J. Steuding, Statistical properties of the Calkin-Wilf " +
                "tree: real and p-adic distribution, arXiv:0801.0054 (abstract page, and the " +
                "HTML through a page-reading tool, not line by line): Section 6 and Theorem 8 " +
                "show that the classes mod p of the Calkin-Wilf tree reach every point of the " +
                "projective line over F_p with limiting frequency 1/(p+1), again only at the " +
                "constant 1. Its relation to the derivation for the constant 1 is an analogue on " +
                "the projective line; this is an inference of this Blueprint, not a statement " +
                "of the paper: under the convention x / 0 = 0 a left step with vanishing " +
                "denominator gives 0 instead of infinity, and the vertex set at the constant 1 " +
                "in characteristic p is F_p, not the projective line over F_p.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived; the theorem is proved in this repository " +
                "from a frozen theorem, and no novelty is claimed. The constant 1 over the " +
                "rationals is the Calkin-Wilf tree, compiled in the frozen edgeVertex_one_iff. " +
                "At the constant 1/2 the frozen Blueprint of EdgeHalf already gives the hand " +
                "derivation over each prime field of odd characteristic and the computation for " +
                "the 302 odd primes below 2000, as described above. Scope read for the constant " +
                "1/2: the works listed, with their extents, in the literature paragraph of the " +
                "frozen Blueprint of EdgeHalf, and the reading recorded for the Blueprint of " +
                "EdgeSpecialization; neither was opened again for this module. Nothing was " +
                "found in that scope on which elements of F_p the tree reaches at the constant " +
                "1/2. The works were read only in part, and not finding a statement in this " +
                "scope does not show that none exists.")),
            Paragraph(Text(
                "Classification: content. Utility none: the theorem is a general statement over " +
                "every field of positive characteristic, not a finite computation, " +
                "enumeration, checker or numeric reduction. The module has no private " +
                "declarations.")))));
}
