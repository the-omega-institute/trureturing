using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgePrimeFieldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every field the vertices of the edge subdivision with constant 1 are exactly the " +
        "images of the positive rationals, and in a field of characteristic p != 0 with 2 != 0 " +
        "the vertices with constant 1/2 are exactly the images of the natural numbers other " +
        "than -1.",
        H("Edge vertices at the constants 1 and 1/2 over prime fields"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam, with the division of Lean, so x / 0 = 0. Before " +
                "this module the vertex set at the constant 1 was classified over the rationals " +
                "only (the frozen edgeVertex_one_iff of EdgeSubdivision: EdgeVertex 1 t holds " +
                "if and only if 0 < t), and the vertex set at the constant 1/2 was described in " +
                "every field by an existence statement (the frozen edgeVertex_half_iff of " +
                "EdgeHalf). This module classifies the vertices at the constant 1 in every field " +
                "and the vertices at the constant 1/2 in every field of odd characteristic.")),
            Describe.Lean(
                DescribeId.Create("edge-one-rat"),
                DeclarationHandle.Create(Module + "edgeVertex_one_iff_exists_rat"),
                H("The vertices at the constant 1 in every field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field and t in F. Then t is a vertex with constant 1 if and " +
                        "only if t is the image (q : F) of a rational number q > 0. Truth " +
                        "anchor: the theorem edgeVertex_one_iff_exists_rat, compiled in this " +
                        "module with the axioms propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). A private lemma states the equivalent " +
                        "form: t is a vertex with constant 1 if and only if t = a / b for " +
                        "natural numbers a > 0 and b > 0 with b != 0 in F. Its forward direction " +
                        "is an induction on the vertex. The root is 1 / 1. The right map sends " +
                        "a / b to 1 + a / b = (a + b) / b. The left map sends a / b to (a / b) / " +
                        "(1 + a / b); if a + b != 0 in F this is a / (a + b), and if a + b = 0 in " +
                        "F, which happens only in positive characteristic, the denominator 1 + a " +
                        "/ b vanishes and the value is 0 = (a + b) / 1 under the convention x / " +
                        "0 = 0. Its backward direction: a / b > 0 is a vertex with constant 1 " +
                        "over the rationals by the frozen edgeVertex_one_iff, and the frozen " +
                        "edgeVertex_of_specialization of EdgeSpecialization carries it to F with " +
                        "A = Z, F0 = Q, lam0 = 1, lam = 1, G the constant polynomial a and H the " +
                        "constant polynomial b. Its hypotheses are discharged as follows: hlam " +
                        "(lam = 0 only if lam0 = 0) holds because 1 != 0 in F; hker (two integer " +
                        "polynomials with equal values at lam0 have equal values at lam) holds " +
                        "because the value of an integer polynomial N at 1 is the image of the " +
                        "integer N(1), so equal values in Q give equal integers, the map from Z " +
                        "to Q being injective, and hence equal values in F; hGH (G(lam) != 0 or " +
                        "H(lam) != 0) holds by its second disjunct H(1) = b != 0 in F. The " +
                        "conclusion G(1) / H(1) = a / b is the slope t. " +
                        "The theorem follows from the lemma. Forward: a / b is the image of the " +
                        "positive rational a / b, since the denominators 1 of a and b in Q and the " +
                        "numerator b are nonzero in F (Mathlib's Rat.cast_div_of_ne_zero). " +
                        "Backward: by Mathlib's Rat.cast_def the image of q is num / den with " +
                        "num > 0 the numerator and den > 0 the denominator of q. If den = 0 in F " +
                        "the image is 0, which is den / 1; otherwise it is num / den with num a " +
                        "positive natural number.")),
                    Paragraph(Text(
                        "Strength and necessity. The theorem has no hypotheses on F or t. Over " +
                        "the rationals it gives back the frozen edgeVertex_one_iff, since the " +
                        "image of a rational in Q is the rational itself (hand derivation). The " +
                        "natural-number form of the private lemma is equivalent to it and is " +
                        "consumed by it; it is not stated publicly. " +
                        "In positive characteristic p the cast of a rational sends every q whose " +
                        "reduced denominator is divisible by p to 0, by the definition num / den " +
                        "and the convention x / 0 = 0; for instance 1/3 has image 0 in ZMod 3, " +
                        "and 0 is a vertex with constant 1 there (compiled in Lean outside the " +
                        "repository against this module). This does not affect the statement: " +
                        "0 is also the image of the positive rational p, which is a natural " +
                        "number, and the proof handles a vanishing denominator by passing to " +
                        "den / 1. " +
                        "Consequences (hand derivations from the compiled theorem). In " +
                        "characteristic zero the cast is injective and the vertices with " +
                        "constant 1 are the positive rationals of the prime field. In " +
                        "characteristic p > 0 every element of the prime field is the image of a " +
                        "positive natural number (n and n + p have the same image), so the " +
                        "vertices with constant 1 are exactly the prime field; in characteristic " +
                        "two these are 0 and 1.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 1 in EdgeVertex 1 t " +
                        "as the value of its numeral instance: the state is the instance OfNat F " +
                        "1 that supplies the constant, with the field as parameter, and the " +
                        "actual readout is the value of that instance. The rejected reading puts " +
                        "the constant 2 in its place and fails over the rationals at the slope " +
                        "2: 2 is a positive rational, while 2 is not a vertex with constant 2, " +
                        "because by the frozen edgeVertex_num_add_den of EdgeSubdivision, taken " +
                        "with d = 3, which divides 2 * 2 - 1, every vertex t with constant 2 has " +
                        "t.num + t.den coprime to 3, and 2 + 1 = 3 (compiled in the registration " +
                        "of this theorem, with the rationals lifted to every universe)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-half-char-p"),
                DeclarationHandle.Create(Module + "edgeVertex_half_iff_of_charP"),
                H("The vertices at the constant 1/2 in odd characteristic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic p with (hp) p != 0 and (h2) 2 != 0 " +
                        "in F, and t in F. Then t is a vertex with constant 2^(-1) if and only " +
                        "if t is the image (n : F) of a natural number n and t != -1. The " +
                        "characteristic p is then an odd prime; this is not assumed. Truth " +
                        "anchor: the theorem edgeVertex_half_iff_of_charP, compiled in this " +
                        "module with the axioms propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Since p != 0, p is prime (Mathlib's " +
                        "CharP.char_is_prime_of_pos), and ZMod.castHom gives a ring map phi " +
                        "from ZMod p to F; for z in ZMod p, phi z is the image of the natural " +
                        "number z.val. Both directions rewrite with the frozen " +
                        "edgeVertex_half_iff of EdgeHalf, which states that t is a vertex with " +
                        "constant 2^(-1) if and only if t j = 2^k - j for some natural numbers " +
                        "0 < j < 2^k and, if 2 = 0, t is 0 or 1; under h2 the second condition " +
                        "holds by its first disjunct. Forward: t j = 2^k - j reads (t + 1) j = " +
                        "2^k, which is nonzero by h2, so t + 1 != 0 and j != 0 in F; then t = " +
                        "2^k / j - 1 is phi of the element 2^k / j - 1 of ZMod p, hence the " +
                        "image of the natural number representing it. Backward: let t = n with " +
                        "n + 1 != 0 in F. Take k = p and for j the natural number z.val " +
                        "representing z = 2^p / (n + 1) in ZMod p. Its image phi z = 2^p / (n + " +
                        "1) is nonzero in F, so z != 0 and j > 0; j < p < 2^p; and in F, j = 2^p " +
                        "/ (n + 1), which gives n j = 2^p - j.")),
                    Paragraph(Text(
                        "Strength and necessity. Each hypothesis is needed: each example below " +
                        "keeps the other hypothesis and makes the equivalence fail. (hp), " +
                        "compiled in Lean outside the repository against this module: over the " +
                        "rationals, of characteristic 0 with 2 != 0, the slope 0 is the image of " +
                        "the natural number 0 and differs from -1, but it is not a vertex with " +
                        "constant 1/2, since t j = 2^k - j at t = 0 forces j = 2^k, against j < " +
                        "2^k. (h2), compiled in Lean outside the repository against this module: " +
                        "in ZMod 2, of characteristic 2 != 0, the root 1 is a vertex with " +
                        "constant 2^(-1), while 1 = -1 there. In characteristic two the frozen " +
                        "edgeVertex_half_iff gives the vertex set {0, 1}, the whole prime field " +
                        "(hand derivation: t = 1 with k = 1, j = 1 and t = 0 with k = 2, j = 2). " +
                        "In characteristic zero the frozen edgeVertex_half_iff gives the vertex " +
                        "set at 1/2 as the slopes 2^k / j - 1 with 0 < j < 2^k (hand derivation: " +
                        "j != 0 in characteristic zero), and the right-hand side of this theorem " +
                        "fails there, by the example given for hp. " +
                        "Change of coordinate (hand derivation, also checked by a Lean " +
                        "computation outside the repository). In the coordinate w = 1 / (t + 1), " +
                        "where t + 1 != 0, t + 2 != 0 and 2 != 0, the right map t -> 1 + 2 t " +
                        "becomes w -> w / 2 and the left map t -> t / (t + 2) becomes w -> (w + " +
                        "1) / 2; the root t = 1 becomes w = 1/2, so in characteristic zero the " +
                        "vertices correspond to the dyadic points j / 2^k of the open unit " +
                        "interval. In characteristic p the backward direction says that the " +
                        "dyadic fractions j / 2^k with 0 < j < 2^k reach every nonzero residue " +
                        "modulo p, since t + 1 runs over the nonzero residues, and the excluded " +
                        "slope t = -1 corresponds to w = infinity. " +
                        "The Blueprint of EdgeHalf records an exact computation outside the " +
                        "repository: for each of the 302 odd primes p below 2000, the vertex set " +
                        "at 1/2 in the field with p elements is every element except -1. This " +
                        "theorem compiles that statement for every field of odd characteristic, " +
                        "with the vertex set given inside the prime field.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 2^(-1) in " +
                        "EdgeVertex 2^(-1) t as the inverse of the numeral 2, with the field as " +
                        "parameter. The rejected reading puts the constant 1 in its place and " +
                        "fails in the field with three elements, of characteristic 3 with 2 != " +
                        "0, at the slope 2: for the constant 1 the slope 2 = 1 + 1 / 1 is the " +
                        "right child of the root, while 2 = -1 there, so the right-hand side " +
                        "fails (compiled in the registration of this theorem, with the field " +
                        "with three elements lifted to every universe)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The constant -1 (hand derivation, not a declaration of this module; also " +
                "checked by a Lean computation outside the repository). In every field the " +
                "vertex set at the constant -1 is {0, 1}. The frozen " +
                "edgeVertex_iff_exists_edgePair of EdgeWordPair, with coefficients in F, states " +
                "that t is a vertex with constant lam exactly when some word l has Q_l(lam) != 0 " +
                "and t Q_l(lam) = P_l(lam). The frozen edgePair_eval_of_add_one_eq_zero of " +
                "EdgeWordPair, at x = -1, gives for every word the pair of values (1, 1), (-1, " +
                "0) or (0, -1). The second pair has Q_l(-1) = 0 and is excluded, the first gives " +
                "t = 1 and the third gives -t = 0. Conversely 1 is the root and 0 is reached by " +
                "the one-letter word of a right step, with values (0, -1): the right map sends 1 " +
                "to 1 + 1 / (-1) = 0. In characteristic two, -1 = 1, and this agrees with the " +
                "first theorem.")),
            Paragraph(Text(
                "Relation to the frozen modules. EdgeSubdivision provides EdgeVertex, " +
                "edgeVertex_one_iff (over the rationals, EdgeVertex 1 t holds if and only if 0 < " +
                "t) and edgeVertex_num_add_den (for a rational constant lam, every vertex t has " +
                "t.num + t.den coprime to every odd divisor of 2 lam.num - lam.den). " +
                "EdgeSpecialization provides edgeVertex_of_specialization (vertices are " +
                "carried along a specialization of the constant that preserves equalities " +
                "between values of polynomials and keeps a nonzero constant nonzero). EdgeHalf " +
                "provides edgeVertex_half_iff. The first theorem uses edgeVertex_one_iff and " +
                "edgeVertex_of_specialization; the second uses edgeVertex_half_iff; " +
                "edgeVertex_num_add_den is used only in the registration of the first theorem.")),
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
                "mechanism of the backward direction of the first theorem. G. Alkauskas and J. " +
                "Steuding, Statistical properties of the Calkin-Wilf tree: real and p-adic " +
                "distribution, arXiv:0801.0054 (abstract page, and the HTML through a " +
                "page-reading tool, not line by line): Section 6 and Theorem 8 show that the " +
                "classes mod p of the Calkin-Wilf tree reach every point of the projective line " +
                "over F_p with limiting frequency 1/(p+1); this is the case of characteristic p " +
                "of the first theorem, on the projective line instead of under the convention x " +
                "/ 0 = 0.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived, for both theorems; both are proved in this " +
                "repository from frozen theorems, and no novelty is claimed. The case of the " +
                "constant 1 over the rationals is the Calkin-Wilf tree, compiled in the frozen " +
                "edgeVertex_one_iff, and its reduction modulo p is attested on the projective " +
                "line (Alkauskas and Steuding; Reznick, for consecutive pairs of Stern's " +
                "sequence). At the constant 1/2 the change of coordinate w = 1 / (t + 1) turns " +
                "the second theorem into the elementary fact that dyadic fractions reach every " +
                "nonzero residue modulo an odd prime; a statement for every field of odd " +
                "characteristic with the convention x / 0 = 0 was not found in the scope read. " +
                "The works were read only in part, and not finding a statement in this scope " +
                "does not show that none exists.")),
            Paragraph(Text(
                "Classification: content. Utility none: both theorems are general statements " +
                "over every field and over every field of odd characteristic, not finite " +
                "computations, enumerations, checkers or numeric reductions. Private lemmas and " +
                "their consumers: the natural-number form of the first classification is " +
                "consumed by edgeVertex_one_iff_exists_rat.")))));
}
