using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeGoldenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeGolden.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a root lam of X^2 + X - 1 in a field of characteristic zero and the positive root " +
        "lam0 of the same polynomial in a linearly ordered field, every vertex of the edge " +
        "subdivision with constant lam is a + b lam with rational a and b, and a + b lam is a " +
        "vertex exactly when a + b lam0 is positive.",
        H("The vertices of an edge at a root of X^2 + X - 1"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam. " +
                "This module classifies the vertices when lam is a root of X^2 + X - 1, the " +
                "constant (sqrt 5 - 1) / 2 and its conjugate -(1 + sqrt 5) / 2 over the reals. " +
                "There lam (1 + lam) = 1, so lam is a unit of Z[lam], and both maps are " +
                "Moebius maps with matrices over Z[lam] of determinant lam, a unit; reading a " +
                "vertex backward introduces no denominators (hand derivation; the compiled " +
                "proof below makes this precise through the descent on integer coordinates).")),
            Describe.Lean(
                DescribeId.Create("edge-golden"),
                DeclarationHandle.Create(Module + "edgeVertex_golden"),
                H("Classification of the vertices at a root of X^2 + X - 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic zero with lam^2 + lam = 1, and let R " +
                        "be a linearly ordered field with lam0^2 + lam0 = 1 and 0 < lam0 (the " +
                        "ordered model). Then (1) every vertex t of EdgeVertex lam has the form " +
                        "t = a + b lam with rational a and b, and (2) for all rationals a and b, " +
                        "a + b lam is a vertex if and only if a + b lam0 > 0 in R. " +
                        "Truth anchor: the theorem edgeVertex_golden, compiled in this module " +
                        "with the axioms propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Three readings of the statement (each derived from the theorem in a few " +
                        "lines and checked in Lean outside the repository against this module; " +
                        "they are not declarations of the module). (1) R = F an ordered field " +
                        "and lam0 = lam the positive root: t is a vertex if and only if 0 < t " +
                        "and t = a + b lam for some rationals a and b. (2) R = F an ordered " +
                        "field, lam < 0 the negative root and lam0 = -1 - lam: for all rationals " +
                        "a and b, a + b lam is a vertex if and only if 0 < a + b (-1 - lam), " +
                        "that is when its conjugate is positive. (3) R = the reals with lam0 = " +
                        "(sqrt 5 - 1) / 2 and F any field of characteristic zero with a root " +
                        "lam, for example the complex numbers or an abstract copy of Q(sqrt 5): " +
                        "a + b lam is a vertex if and only if a + b (sqrt 5 - 1) / 2 > 0. The " +
                        "statement has two fields because the vertex set is defined in F without " +
                        "any order, while the criterion needs an ordering of Q(lam), which the " +
                        "ordered model supplies; this form implies the ordered-field form (1), " +
                        "and the converse implication is not available without an order on F.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Norm form: u^2 - u v - v^2 is the " +
                        "product of u + v lam and its conjugate u - v - v lam. Over the integers " +
                        "it vanishes only at (0, 0): four times it is (2 u - v)^2 - 5 v^2, the " +
                        "norm of (2 u - v) + v sqrt 5 in Z[sqrt 5], and Mathlib's " +
                        "Zsqrtd.norm_eq_zero for d = 5, which is not the square of an integer, " +
                        "says that this norm vanishes only at 0; clearing denominators gives the " +
                        "same over the rationals. Hence an element a + b lam with rational " +
                        "coordinates is 0 only when a = b = 0, which uses that F has " +
                        "characteristic zero, and rational coordinates are unique. Product and " +
                        "inverse are computed in coordinates: the inverse of c + d lam is ((c - " +
                        "d) - d lam) / (c^2 - c d - d^2). Forward direction: induction on the " +
                        "vertex carries a pair of rational coordinates whose model value a + b " +
                        "lam0 is positive. The root has (1, 0). The right map gives (1 + a + b, " +
                        "a), with model value 1 + (a + b lam0) / lam0 > 0. The left map gives " +
                        "the coordinates of lam t / (1 + lam t) through the product and inverse " +
                        "rules, and the same rational formula evaluated at lam0 is lam0 t0 / (1 " +
                        "+ lam0 t0) > 0. Uniqueness of coordinates then turns the positive pair " +
                        "into the given pair.")),
                    Paragraph(Text(
                        "Descent (compiled in this module). For integers m, n, p, q with x = m " +
                        "+ n lam0 > 0 and y = p + q lam0 > 0, the quotient (m + n lam) / (p + q " +
                        "lam) is a vertex. If x > y, the pair is replaced by (m - p, n - q) and " +
                        "(p + q, p), that is alpha / beta = 1 + s / lam with s = (alpha - beta) " +
                        "/ ((1 + lam) beta), a right step. If x < y, it is replaced by (m + n, " +
                        "m) and (p - m, q - n), that is alpha / beta = lam s / (1 + lam s) with " +
                        "s = (1 + lam) alpha / (beta - alpha), a left step. If x = y the " +
                        "coordinates agree by the norm form and the quotient is the root 1. " +
                        "What decreases: the sum x + y drops by lam0^2 times the smaller of x " +
                        "and y. The conjugate values a = m - n - n lam0 and b = p - q - q lam0 " +
                        "become (a - b, -lam0 b) or (-lam0 a, b - a), and a common bound H on " +
                        "|a|, |b| and |a - b| is preserved, because the new difference is lam0 " +
                        "a + lam0^2 (a - b) or its analogue and lam0 + lam0^2 = 1. The smaller " +
                        "model value times the absolute value of its conjugate is the absolute " +
                        "value of a nonzero integer, at least 1, so the smaller value is at " +
                        "least 1 / H and (x + y) H drops by at least lam0^2 per step. The " +
                        "descent is an induction on a natural number k with (x + y) H <= k " +
                        "lam0^2. " +
                        "Backward direction: for a + b lam0 > 0 take a common denominator d > 0 " +
                        "and apply the descent to (a d, b d) and (d, 0) with H = |a d - b d - b " +
                        "d lam0| + d; the bound k = 4 (|m| + |n| + d)(|m| + 2 |n| + d) is read " +
                        "off the integer coordinates, using 1 <= 4 lam0^2. No Archimedean " +
                        "hypothesis on R is used.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. The hypothesis 0 < lam0 cannot be dropped " +
                        "(checked in Lean outside the repository against this module): take F = " +
                        "R = the reals and lam = lam0 = -(1 + sqrt 5) / 2, the negative root, " +
                        "and (a, b) = (0, 1). The right side 0 < lam0 is false. The left side " +
                        "holds: lam is a vertex, by the theorem applied with the positive root " +
                        "-1 - lam0 = (sqrt 5 - 1) / 2 as model, since 0 < 0 + 1 (-1 - lam0); " +
                        "directly, lam is the left child of the right child 2 + lam of 1 for " +
                        "either root. So the direction from vertex to positivity fails; with " +
                        "lam0 < 0 the roles of the two roots are exchanged, as in reading (2). " +
                        "Characteristic zero cannot be dropped: in a field F of characteristic p " +
                        "> 0, for every lam and every ordered model, conclusion (2) fails, " +
                        "because the rationals p and -p both become 0 in F, so the coordinate " +
                        "pairs (p, 0) and (-p, 0) name the same element, while 0 < p holds and 0 " +
                        "< -p fails in R (checked in Lean outside the repository against this " +
                        "module, for every field F with CharP F p and p != 0, and at F = ZMod 5 " +
                        "with the root lam = 2). Which elements are vertices in characteristic p " +
                        "is a different question. An exact computation outside the repository " +
                        "(exact arithmetic in the prime field or in its quadratic extension, " +
                        "with x / 0 = 0) found that for each of the 46 primes p below 200 and " +
                        "each root lam of X^2 + X - 1 in the field F_p(lam) generated by it, the " +
                        "vertex set is the whole field F_p(lam); no proof of this is given here. " +
                        "Conclusion (1) holds in every field (hand derivation, not compiled in " +
                        "this repository). The casts of the rationals into F are exactly the " +
                        "elements of the prime field: every element of the prime field is the " +
                        "cast of a rational (in positive characteristic already the cast of an " +
                        "integer), and the cast of a rational is its numerator divided " +
                        "by its denominator in F, which lies in the prime field also when the " +
                        "denominator is 0 in F (the quotient is then 0). So the elements a + b " +
                        "lam with rational a and b are the elements x + y lam with x and y in " +
                        "the prime field. Since lam^2 = 1 - lam they form a subring of F of " +
                        "dimension at most 2 over the prime field, hence a subfield; it contains " +
                        "1 and the nonzero element lam, so it is closed under the left and right " +
                        "maps, and it contains every vertex. The compiled proof covers " +
                        "characteristic zero, where this is conclusion (1) of the theorem. The " +
                        "hypotheses lam^2 + lam = 1 and lam0^2 + lam0 = 1 fix the object of the " +
                        "theorem: it is about roots of X^2 + X - 1. The two conclusions do not " +
                        "imply each other: (2) says nothing about elements not written in the " +
                        "coordinates a + b lam, which (1) excludes from the vertices, and (1) " +
                        "does not say which pairs give vertices. The form per coordinate pair is " +
                        "stated rather than EdgeVertex lam t <-> exists a b, t = a + b lam and 0 " +
                        "< a + b lam0: that form follows from (1) and (2), while the converse " +
                        "needs uniqueness of coordinates, and (2) gives the decision procedure " +
                        "directly (the sign of a + b lam0).")),
                    Paragraph(Text(
                        "Registration. The registration reads the model value a + b lam0 on the " +
                        "right of the equivalence as a function of the root lam0 of the ordered " +
                        "field, with the ordered field and the rationals a and b as parameters; " +
                        "the actual readout is a + b lam0 itself. The rejected reading puts the " +
                        "other root -1 - lam0 in its place and fails over the reals at lam = " +
                        "lam0 = (sqrt 5 - 1) / 2 and (a, b) = (0, 1): lam is a vertex by the " +
                        "theorem, while 0 < 0 + 1 (-1 - lam0) is false (compiled in the " +
                        "registration of this theorem)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Relation to the frozen modules. EdgeSubdivision defines EdgeVertex and proves " +
                "edgeVertex_one_iff: over the rationals, EdgeVertex 1 t holds if and only if 0 < " +
                "t; and all_pos_edgeVertex_iff: for a rational constant lam, every positive " +
                "rational slope is a vertex if and only if lam = 1. Its Blueprint adds that the " +
                "restriction to rational constants is necessary, since over the reals the " +
                "constant lam = (sqrt 5 - 1) / 2 reaches every positive rational slope, by a " +
                "hand computation that it does not formalize. This module proves that statement " +
                "and more: by reading (1), at that constant the vertices are exactly the " +
                "positive elements of Q(lam), every positive rational among them. EdgeBackward " +
                "gives, for a positive constant of an ordered field, the exact criterion " +
                "edgeVertex_iff_exists_iterate that decides each slope by reading it backward to " +
                "1; it is a criterion per slope, not a closed form, and this module does not use " +
                "it. EdgeWordPair attaches to each word of left and right steps a pair of " +
                "polynomials P_l and Q_l and proves edgeVertex_iff_exists_edgePair: in every " +
                "field, t is a vertex at the constant lam exactly when some word l has Q_l(lam) " +
                "nonzero and t Q_l(lam) = P_l(lam). That parametrizes the vertices by words and " +
                "does not say which elements of the field occur; this module does not use it. " +
                "EdgeHalf proves edgeVertex_half_iff: in every field, t is a vertex at the " +
                "constant 1/2 exactly when t j = 2^k - j for some naturals 0 < j < 2^k and, if 2 " +
                "= 0 in the field, t is 0 or 1. Among the public theorems of this repository on " +
                "EdgeVertex, the other closed-form classifications are thus lam = 1 over the " +
                "rationals and lam = 1/2 over every field; this module gives the first " +
                "irrational constant whose vertex set is completely classified here.")),
            Paragraph(Text(
                "Relation to Stern polynomials (hand derivation, not compiled in this " +
                "repository). The Stern polynomials of Klavzar, Milutinovic and Petr, Stern " +
                "polynomials, Adv. in Appl. Math. 39 (2007) 86-95, are B_0 = 0, B_1 = 1, B_(2n) " +
                "= x B_n and B_(2n+1) = B_n + B_(n+1). They satisfy B_(2^m + k) = B_(2^m - k) + " +
                "x B_k for 0 <= k <= 2^m, by induction on m with k even and k odd. For a nonzero " +
                "constant lam and mu = 1 / lam, the left map is t -> t / (mu + t) and the right " +
                "map is t -> 1 + mu t; by the identity they send B_a(mu) / B_b(mu), with a and b " +
                "odd and a + b = 2^m, to B_a(mu) / B_(a + 2b)(mu) and to B_(2a + b)(mu) / " +
                "B_b(mu), as long as no denominator vanishes (for instance in an ordered field " +
                "with lam > 0). There the slopes reached from 1 in n steps are the B_a(mu) / " +
                "B_b(mu) with a and b odd and a + b = 2^(n+1), and every such pair occurs. At a " +
                "root lam of X^2 + X - 1, mu = 1 / lam = 1 + lam, the golden ratio for the " +
                "positive root. So over an ordered field with lam the positive root, the theorem " +
                "says: the positive elements a + b lam with rational a and b are exactly the " +
                "ratios B_a(1 + lam) / B_b(1 + lam) with a and b odd and a + b a power of two. " +
                "The identity was checked by exact computation outside the repository for m <= " +
                "10 and all 0 <= k <= 2^m, and the description of the slopes reached in n steps " +
                "was checked by exact computation in Q(sqrt 5) at the positive root for n <= 10. " +
                "The introduction of that paper states B_n(2) = n. Extent read of that paper: " +
                "the whole text was read for the Blueprint of the module EdgeHalf, in a text " +
                "extracted from a scan of the published article, and that Blueprint records that " +
                "the paper states neither the identity above nor the identification of the edge " +
                "subdivision with these ratios, its closest statement being Lemma 7, a " +
                "recurrence reflected around 2^k for the coefficient of t in B_(2n-1); for this " +
                "text only the abstract, the definition, the sentence on B_n(2) = n and Lemma 7 " +
                "were read in that extracted text, and the publisher's page could not be opened. " +
                "The works read on Stern polynomials and on q-deformed rationals are listed in " +
                "the next paragraph.")),
            Paragraph(Text(
                "Stern polynomials and q-deformed rationals in the literature, with the extent " +
                "read of each work by an assistant; none was opened again for this text. M. Ulas " +
                "and O. Ulas, On certain arithmetic properties of Stern polynomials, " +
                "arXiv:1102.5109 (abstract, introduction, Section 2 up to Theorem 2.7, the " +
                "headings of the other theorems and a word search of the rest): Theorem 2.5, " +
                "B_(k+1) B_(2^n - k) - B_k B_(2^n - k - 1) = t^n, and Corollary 2.6(2), gcd(B_a, " +
                "B_b) = 1 for odd a and b with a + b = 2^n, concern the pairs of indices that " +
                "occur above; the part read has no tree of ratios and no value at an algebraic " +
                "number. D. Altizio, Zeros of Stern polynomials in the complex plane, " +
                "arXiv:2511.03847 (abstract, Sections 1 to 3 and 6, and the references): a " +
                "continued fraction for ratios of Stern polynomials, credited there to Schinzel " +
                "and to Reznick; the part read does not mention the golden ratio and asks no " +
                "question about the set of values. A. Schinzel, Stern polynomials as numerators " +
                "of continued fractions, Bull. Polish Acad. Sci. Math. 62 (2014) 23-27: abstract " +
                "only. R. P. Stanley and H. S. Wilf, Refining the Stern diatomic sequence " +
                "(preprint; abstract and Section 7): for another family of polynomials and a " +
                "fixed integer t >= 1 it asks which values the ratios of consecutive polynomials " +
                "take, and gives partial results. S. Morier-Genoud and V. Ovsienko, q-deformed " +
                "rationals and irrationals (lecture notes, 2025; introduction, Sections 3.2, 7.1 " +
                "and 7.2, and a word search): q is a formal variable there. A. Bapat, L. Becker " +
                "and A. Licata, q-deformed rational numbers and the 2-Calabi-Yau category of " +
                "type A2, arXiv:2202.07613 (Section 1, Definitions 2.3 to 2.6, Theorem 2.11 with " +
                "the first lines of its proof, and Proposition 2.13): for a fixed positive real " +
                "q the q-deformed rationals are real numbers and the deformation preserves the " +
                "order of the rationals. In the generators x -> (x - 1) / q and x -> x / (x + 1 " +
                "/ q) of the q-deformed modular group of that paper, the left map of the edge " +
                "subdivision is the second generator at q = lam and the right map is the inverse " +
                "of the first generator at q = 1 / lam (hand derivation), so the pair of this " +
                "module takes the two generators at different values of q. Further works opened, " +
                "with their extent: M. Ulas, arXiv:1102.5111, on the degrees of Stern " +
                "polynomials, and M. Gawron, arXiv:1401.3553, on their rational roots (title " +
                "lines and a word search for golden, sqrt 5, Calkin, tree and ratio; nothing " +
                "relevant to ratios or to the golden ratio); Dilcher and Ericksen, Continued " +
                "fractions and polynomials related to hyperbinary representations, Bull. Polish " +
                "Acad. Sci. Math. 66 (2018) 9-29 (abstract page only; it extends Schinzel's " +
                "result to bivariate Stern polynomials and says nothing on values at fixed " +
                "parameters); Wakhare et al., Hyper b-ary expansions and Stern polynomials, " +
                "Integers 20 (2020) A88, arXiv:1810.11096 (abstract and a word search for " +
                "golden: the golden ratio occurs only as a growth rate and as a limit of " +
                "Fibonacci type); Mansour and Shattuck, arXiv:1503.03949, and Shakov, " +
                "arXiv:2405.03552 (abstracts only, not relevant). One work that may bear on " +
                "values at the golden ratio was not opened: D. Altizio, On Stern polynomials and " +
                "their zeroes, PhD thesis, University of Illinois Urbana-Champaign, 2025. An " +
                "excerpt shown by a search engine says that the thesis proves a result about " +
                "S_n(phi) for the golden ratio phi; the page of the thesis refused the request, " +
                "so the statement of that result is not known here. Within the extent read, no " +
                "work states the description of the slopes by ratios of Stern polynomials or the " +
                "classification of this module.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived. The classification is proved in this " +
                "repository and no novelty is claimed: the tree itself is attested in the " +
                "literature, no statement of the classification was found in the scope recorded " +
                "here and in the previous paragraph, and one identified work was not opened (the " +
                "thesis named there). Not finding a statement in this scope does not show that " +
                "none exists. Closest source: Degli Esposti, Isola and Knauf, Generalized Farey " +
                "trees, transfer operators and phase transitions, Comm. Math. Phys. 275 (2007), " +
                "arXiv:math-ph/0606020. Extent read: Sections 2 and 3.1, read by an assistant, " +
                "whose record also states that the text does not mention the golden ratio, sqrt " +
                "5 or quadratic fields; the paper was not opened again for this text. The paper " +
                "defines a family of interval maps F_r between the tent map (r = 0) and the " +
                "Farey map (r = 1), with left branch (2 - r) x / (1 - r x) on [0, 1/2] and right " +
                "branch F_r(1 - x), and the tree T(r) of preimages of 0; its Lemma 3.4 describes " +
                "the vertex set arithmetically only at r = 0 (dyadic rationals) and r = 1 (the " +
                "rationals in (0, 1)); for general r the paper describes the vertices as ratios " +
                "of irreducible polynomials over Z with positive coefficients in rho = 2 - r, " +
                "the nearest analogue, among the works read, of the description by ratios of " +
                "Stern polynomials above. The identification of the edge tree at lam = 1 / phi " +
                "with T(r) at r = 2 - phi is an inference recorded by that assistant and not in " +
                "the paper (hand derivation, not verified for this text). Adjacent results on " +
                "the same field with other, unimodular maps, as read by that assistant: Davis " +
                "and Lelievre, arXiv:1810.11310 (the tree of periodic directions of the golden " +
                "L, slopes in Q(sqrt 5)); Taha, arXiv:1810.10668 (a Stern-Brocot process for " +
                "Hecke groups); Breitkopf, Kessebohmer and Pohl, arXiv:2402.04784 (generalized " +
                "Farey maps for Hecke groups, quoting that the cusp set of the Hecke group G_5 " +
                "meets [0, 1] in Q(sqrt 5)); Masakova, Vavra and Veneziano, arXiv:1911.07670 " +
                "(finiteness of beta-continued fractions over quadratic fields). Works cited in " +
                "those sources and not opened by the assistant or for this text: Leutbecher (the " +
                "cusp set of G_5 is Q(sqrt 5) with infinity), Rosen, Bernat. On the Calkin-Wilf " +
                "side the same assistant recorded the (p, q)-tree of Mansour and Shattuck (its " +
                "definition covers real p and q; no theorem on the set of vertices), the forests " +
                "of Nathanson (integer matrices) and the (u, v)-Calkin-Wilf forest (integers), " +
                "without a more detailed extent. None of the works in this paragraph was opened " +
                "for this text. Within the extent read, none of these works states the " +
                "classification of this module or a short derivation of it.")),
            Paragraph(Text(
                "Classification: content. Utility none: there is no downstream consumer in " +
                "this delivery; the theorem is a general statement over every field of " +
                "characteristic zero and every ordered model, not a finite computation. " +
                "Private lemmas and their consumers: the integer and rational norm lemmas, " +
                "the coordinate rules for product, inverse, left and right maps, the two step " +
                "identities and the three bounds in the ordered field are consumed by the " +
                "forward induction, the descent lemma and the backward direction, which are " +
                "consumed by edgeVertex_golden.")))));
}
