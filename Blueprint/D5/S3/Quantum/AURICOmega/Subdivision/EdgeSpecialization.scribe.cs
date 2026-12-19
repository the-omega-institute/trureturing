using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeSpecializationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeSpecialization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For constants lam0 and lam in two fields with algebra maps from a commutative semiring " +
        "A, lam = 0 only if lam0 = 0, and any two polynomials over A with equal values at lam0 " +
        "having equal values at lam, a vertex G(lam0) / H(lam0) of the edge subdivision with " +
        "constant lam0 gives the vertex G(lam) / H(lam) with constant lam whenever G(lam) != 0 " +
        "or H(lam) != 0; in a field of characteristic p > 0, at a root lam of X^2 + X - 1, the " +
        "vertices are exactly the elements a + b lam with integers a and b.",
        H("Specialization of edge vertices and the golden constant in positive characteristic"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam, with the division of Lean, so x / 0 = 0. This " +
                "module proves that vertices are carried along every specialization of the " +
                "constant that preserves equalities between values of polynomials and keeps a " +
                "nonzero constant nonzero, and uses this to classify the vertices at a root of " +
                "X^2 + X - 1 in every field of positive characteristic.")),
            Describe.Lean(
                DescribeId.Create("edge-specialization"),
                DeclarationHandle.Create(Module + "edgeVertex_of_specialization"),
                H("Vertices are carried along a specialization of the constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be a commutative semiring, F0 and F fields with algebra maps from " +
                        "A, lam0 in F0 and lam in F. Assume (hlam) lam = 0 only if lam0 = 0, and " +
                        "(hker) any two polynomials N1 and N2 over A with N1(lam0) = N2(lam0) " +
                        "have N1(lam) = N2(lam). Then for polynomials G and H over A with (hGH) " +
                        "G(lam) != 0 or H(lam) != 0, if G(lam0) / H(lam0) is a vertex with " +
                        "constant lam0, then G(lam) / H(lam) is a vertex with constant lam. " +
                        "Truth anchor: the theorem edgeVertex_of_specialization, compiled in " +
                        "this module with the axioms propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Write (P_l, Q_l) for the polynomial " +
                        "pair of a word l of left and right steps (module EdgeWordPair). A " +
                        "private lemma shows by induction on the word that at a nonzero constant " +
                        "P_l and Q_l never vanish together: the left step sends (P, Q) to (X P, " +
                        "Q + X P) and the right step to (X Q + P, X Q), and in both cases a " +
                        "common zero of the new pair at lam != 0 is a common zero of the old " +
                        "pair. Taking N2 = 0 in hker, a polynomial vanishing at lam0 vanishes at " +
                        "lam. If lam = 0, then lam0 = 0 by hlam, and with constant 0 every " +
                        "vertex is 0 or 1 (the left map gives 0 and the right map gives 1). If " +
                        "G(lam0) / H(lam0) = 0, then G or H vanishes at lam0, hence at lam, and " +
                        "G(lam) / H(lam) = 0 is a vertex. If G(lam0) / H(lam0) = 1, then G(lam0) " +
                        "= H(lam0), so G(lam) = H(lam) by hker, and G(lam) / H(lam) is 1 or 0 / " +
                        "0 = 0, a vertex either way. Now let lam != 0. The frozen " +
                        "edgeVertex_iff_exists_edgePair gives a word l with Q_l(lam0) != 0 and " +
                        "G(lam0) / H(lam0) times Q_l(lam0) equal to P_l(lam0). If H(lam0) = 0, " +
                        "then P_l(lam0) = 0, so P_l(lam) = 0 and H(lam) = 0; by the lemma " +
                        "Q_l(lam) != 0, and the same frozen theorem makes G(lam) / H(lam) = 0 a " +
                        "vertex. If H(lam0) != 0, the polynomials G Q_l and H P_l have equal " +
                        "values at lam0, hence at lam by hker: G(lam) Q_l(lam) = H(lam) " +
                        "P_l(lam). When H(lam) != 0, Q_l(lam) = 0 would give P_l(lam) = 0, " +
                        "contradicting the lemma; so Q_l(lam) != 0, G(lam) / H(lam) times " +
                        "Q_l(lam) equals P_l(lam), and the frozen theorem, read backward at lam, " +
                        "makes G(lam) / H(lam) a vertex. When H(lam) = 0, hGH gives G(lam) != 0, " +
                        "so Q_l(lam) = 0 and P_l(lam) != 0 by the lemma; the word made of a left " +
                        "step followed by l with left and right steps exchanged has the pair (X " +
                        "Q_l, P_l + X Q_l), by the frozen edgePair_map_not, with values 0 and " +
                        "P_l(lam) != 0 at lam, so G(lam) / H(lam) = 0 is a vertex. The proof " +
                        "compares the values of G Q_l and H P_l and uses no subtraction.")),
                    Paragraph(Text(
                        "Strength and necessity. Each hypothesis is needed: each example below " +
                        "keeps the other hypotheses and makes the conclusion fail. (hlam), " +
                        "compiled in the registration of this theorem: A = Z, F0 = Q, lam0 = 3, " +
                        "F = ZMod 3, lam = 0, G = X + 2, H = X + 1. For an integer polynomial P, " +
                        "3 divides P(3) - P(0), so two integer polynomials with equal values at " +
                        "3 have values at 0 that agree in ZMod 3; H(0) = 1; G(3) / H(3) = 5/4 is " +
                        "the right child of the left child 3/4 of 1 with constant 3; but G(0) / " +
                        "H(0) = 2, while with constant 0 every vertex is 0 or 1. (hker), checked " +
                        "in Lean outside the repository against this module: A = Z, F0 = F = Q, " +
                        "lam0 = 1, lam = 1/2, G = 2, H = 1. The slope 2 is a vertex with " +
                        "constant 1 by the frozen edgeVertex_one_iff, and it is not a vertex " +
                        "with constant 1/2 by the frozen edgeVertex_half_iff, since 2 j = 2^k - " +
                        "j would give 3 j = 2^k; the polynomials X and 1 agree at 1 and not at " +
                        "1/2. (hGH), checked in Lean outside the repository against this module: " +
                        "A = Z, F0 = the reals, lam0 the transcendental Liouville number " +
                        "liouvilleNumber 10 of Mathlib, F = Q, lam = 1, G = H = X - 1. By " +
                        "transcendence two integer polynomials with equal values at lam0 are " +
                        "equal, so hker holds; G(lam0) / H(lam0) = 1 is the root; G(1) = H(1) = " +
                        "0, and G(1) / H(1) = 0 / 0 = 0 is not a vertex with constant 1 over the " +
                        "rationals, by edgeVertex_one_iff. The hypotheses are weaker than lam != " +
                        "0, H(lam) != 0 and, over a commutative ring A, the kernel form of hker " +
                        "(every polynomial vanishing at lam0 vanishes at lam); the theorem under " +
                        "these three conditions is a special case (checked in Lean outside the " +
                        "repository against this module). Together with hker, hlam is equivalent " +
                        "to lam = 0 if and only if lam0 = 0, since X vanishes at lam when it " +
                        "vanishes at lam0 (checked in Lean outside the repository); it allows " +
                        "lam0 = lam = 0. For a commutative ring A the equalizer form of hker is " +
                        "equivalent to the kernel form, by passing to N1 - N2 (checked in Lean " +
                        "outside the repository). Over a commutative semiring the kernel form " +
                        "does not suffice: over the naturals a polynomial vanishing at 1 is " +
                        "zero, because its value at 1 is the sum of its coefficients, so the " +
                        "kernel form holds for lam0 = 1 and lam = 1/2, while the conclusion " +
                        "fails for the example given for hker taken with A = N; the equalizer " +
                        "form does not hold there, since 2 and X + 1 agree at 1 and not at 1/2 " +
                        "(checked in Lean outside the repository against this module). The " +
                        "condition hGH is weaker than H(lam) != 0: at A = Z, F0 = F = Q, lam0 = " +
                        "lam = -1, G = X, H = X + 1, where hker holds trivially, H(-1) = 0 and " +
                        "G(-1) = -1, the slope G(-1) / H(-1) = -1 / 0 = 0 is the left child of " +
                        "the root with constant -1, and the theorem applies (checked in Lean " +
                        "outside the repository against this module). When hlam and hker also " +
                        "hold with lam0 and lam exchanged, hGH at lam is equivalent to the same " +
                        "condition at lam0, and two applications show that G(lam0) / H(lam0) is " +
                        "a vertex with constant lam0 if and only if G(lam) / H(lam) is a vertex " +
                        "with constant lam (hand derivation); no separate statement is made for " +
                        "this.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant lam on the left of " +
                        "the equation lam = 0 in the hypothesis hlam as a function of the bound " +
                        "variable lam, with the type F as parameter; the actual readout is lam " +
                        "itself. The field structure of F is not a parameter of this reading, so " +
                        "the rejected reading cannot name a constant of F: it puts in place of " +
                        "lam an element different from lam, chosen by Classical.epsilon whenever " +
                        "one exists. At lam = 0 in ZMod 3 that element is nonzero, so the " +
                        "hypothesis holds for every lam0, and the rejected reading fails at A = " +
                        "Z, F0 = Q, lam0 = 3, F = ZMod 3, lam = 0, G = X + 2, H = X + 1, by the " +
                        "example given for hlam above (compiled in the registration of this " +
                        "theorem, with the integers, the rationals and ZMod 3 lifted to every " +
                        "universe)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-golden-char-p"),
                DeclarationHandle.Create(Module + "edgeVertex_golden_iff_of_charP"),
                H("The vertices at a root of X^2 + X - 1 in positive characteristic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic p with (hp) p != 0, and (h) lam in F " +
                        "with lam^2 + lam = 1. Then for every t in F, t is a vertex with " +
                        "constant lam if and only if t = a + b lam for some integers a and b. " +
                        "The field need not be finite and lam need not generate it; that p is " +
                        "prime follows from p != 0 and is not assumed. Truth anchor: the theorem " +
                        "edgeVertex_golden_iff_of_charP, compiled in this module with the axioms " +
                        "propext, Classical.choice and Quot.sound.")),
                    Paragraph(Text(
                        "Proof of the forward direction (compiled in this module). Induction on " +
                        "the vertex shows that the set S of elements a + b lam with integer a " +
                        "and b contains every vertex. The root 1 is 1 + 0 lam. Since lam (1 + " +
                        "lam) = 1, the inverse of lam is 1 + lam, and the right map sends a + b " +
                        "lam to (1 + a + b) + a lam, using lam^2 = 1 - lam. For the left map, " +
                        "lam t and 1 + lam t lie in S, and lam t / (1 + lam t) is lam t times " +
                        "the inverse of 1 + lam t. The set S is closed under products, with (a + " +
                        "b lam)(c + d lam) = (a c + b d) + (a d + b c - b d) lam, and contains " +
                        "the inverse of each of its elements: for D = u + v lam the product D (u " +
                        "- v - v lam) is the integer n = u^2 - u v - v^2. If n is nonzero in F, " +
                        "the inverse of D is (u - v - v lam) times the inverse of n. If n = 0 in " +
                        "F, then D = 0, with inverse 0 by the convention of Lean, or u - v - v " +
                        "lam = 0, and then D = 2 u - v is an integer. The inverse of an integer " +
                        "that is nonzero in F is an integer: p is prime, the integer is not " +
                        "divisible by p, and a Bezout relation x p + y z = 1 gives the inverse " +
                        "y.")),
                    Paragraph(Text(
                        "Proof of the backward direction (compiled in this module). Let lam0 = " +
                        "(sqrt 5 - 1) / 2, written -goldenConj with Mathlib's goldenConj, the " +
                        "positive real root of X^2 + X - 1. Given integers a and b, the integer " +
                        "m = a + p (|a| + |b| + 1) equals a in F, and m + b lam0 > 0 because p " +
                        ">= 1 and 0 < lam0 < 1. The frozen edgeVertex_golden, applied with F = R " +
                        "= the reals and lam = lam0, makes m + b lam0 a vertex with constant " +
                        "lam0. The specialization theorem above, with A = Z, G = m + b X and H = " +
                        "1, carries it to m + b lam = a + b lam. Its hypothesis hker: for " +
                        "integer polynomials N1 and N2 with equal values at lam0, the difference " +
                        "N1 - N2 has remainder c + d X modulo the monic X^2 + X - 1 with c + d " +
                        "lam0 = 0; since lam0 is irrational, d = 0 and then c = 0, so N1 - N2 is " +
                        "a multiple of X^2 + X - 1 and N1 and N2 have equal values at lam. Its " +
                        "hypothesis hlam holds because lam != 0, since lam (lam + 1) = 1, and " +
                        "hGH holds because H = 1.")),
                    Paragraph(Text(
                        "Strength and necessity. (hp), compiled in the registration of this " +
                        "theorem: in characteristic zero the statement is false. Over the reals " +
                        "at lam = (sqrt 5 - 1) / 2, t = -1 = -1 + 0 lam has integer coordinates, " +
                        "but every vertex with a positive constant is positive (the frozen " +
                        "pos_of_edgeVertex of EdgeSubdivision). The characteristic-zero case is " +
                        "the frozen edgeVertex_golden of EdgeGolden: for a field F of " +
                        "characteristic zero with lam^2 + lam = 1 and an ordered field R with " +
                        "lam0^2 + lam0 = 1 and 0 < lam0, every vertex t has the form a + b lam " +
                        "with rational a and b, and for all rationals a and b, a + b lam is a " +
                        "vertex if and only if a + b lam0 > 0 in R. It is a different form, " +
                        "which needs the ordered model. The two theorems do not imply each " +
                        "other: no field has both characteristic zero and a characteristic p != " +
                        "0, so neither applies where the other does. (h) fixes the object of the " +
                        "theorem, the roots of X^2 + X - 1; without it the statement fails, for " +
                        "instance in ZMod 3 at lam = 0, where 2 = 2 + 0 lam is not a vertex " +
                        "because every vertex with constant 0 is 0 or 1 (checked in Lean outside " +
                        "the repository against this module).")),
                    Paragraph(Text(
                        "Consequence for the computation recorded in EdgeGolden. The Blueprint " +
                        "of EdgeGolden records: \"An exact computation outside the repository " +
                        "(exact arithmetic in the prime field or in its quadratic extension, " +
                        "with x / 0 = 0) found that for each of the 46 primes p below 200 and " +
                        "each root lam of X^2 + X - 1 in the field F_p(lam) generated by it, the " +
                        "vertex set is the whole field F_p(lam); no proof of this is given " +
                        "here.\" That finding is a consequence of this theorem, for every " +
                        "prime p: take F = F_p(lam); the integers map onto the prime field, and " +
                        "since lam^2 = 1 - lam the elements x + y lam with x and y in the prime " +
                        "field form a subring of dimension at most 2 over it, hence a field, " +
                        "which contains lam and so is F_p(lam) (hand derivation from the " +
                        "compiled theorem). The theorem uses the same convention x / 0 = 0. The " +
                        "same Blueprint states, as a hand derivation not compiled in this " +
                        "repository, that in every field every vertex at a root lam of X^2 + X - " +
                        "1 is a + b lam with rational a and b; in positive characteristic the " +
                        "forward direction of this theorem compiles that statement, with integer " +
                        "coordinates.")),
                    Paragraph(Text(
                        "Registration. The registration reads the characteristic p on the left " +
                        "of the hypothesis p != 0 as a function of the bound natural number p, " +
                        "with no parameters; the actual readout is p itself. The rejected " +
                        "reading puts the number 1 in its place, which makes the hypothesis hold " +
                        "for every p and so admits characteristic zero, and fails over the reals " +
                        "at p = 0, lam = (sqrt 5 - 1) / 2 and t = -1 = -1 + 0 lam, by the " +
                        "example given for hp above (compiled in the registration of this " +
                        "theorem, with the reals lifted to every universe)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Relation to the frozen modules. EdgeWordPair attaches to each word l of left " +
                "(true) and right (false) steps the pair edgePair l = (P_l, Q_l): the empty word " +
                "gives (1, 1), a left step (X P, Q + X P) and a right step (X Q + P, X Q); its " +
                "theorem edgePair_map_not states that exchanging left and right steps swaps the " +
                "two polynomials. Its theorem edgeVertex_iff_exists_edgePair states: in a field, " +
                "for every constant lam, a slope t is a vertex exactly when some word l has " +
                "Q_l(lam) != 0 and t Q_l(lam) = P_l(lam), for coefficients in any commutative " +
                "semiring R with an algebra map to the field. It is the source of the transfer: " +
                "the specialization theorem applies it at lam0 to obtain a word and at lam to " +
                "conclude. EdgeGolden proves edgeVertex_golden, quoted above, which supplies the " +
                "vertices in characteristic zero: the backward direction of the second theorem " +
                "uses it over the reals. EdgeSubdivision provides EdgeVertex, pos_of_edgeVertex " +
                "(for a positive constant in an ordered field every vertex is positive) and " +
                "edgeVertex_one_iff (over the rationals, EdgeVertex 1 t holds if and only if 0 < " +
                "t); EdgeHalf provides edgeVertex_half_iff (in every field, t is a vertex with " +
                "constant 1/2 exactly when t j = 2^k - j for some naturals 0 < j < 2^k and, if 2 " +
                "= 0 in the field, t is 0 or 1). The theorems pos_of_edgeVertex, " +
                "edgeVertex_one_iff and edgeVertex_half_iff are used only in the registrations " +
                "and in the necessity examples.")),
            Paragraph(Text(
                "Literature, as read by assistants working on this module, to the extents given " +
                "in parentheses; the bibliographic data were checked against the arXiv listings, " +
                "the indexes of the Journal of Integer Sequences and Crossref (works cited by " +
                "author and year only were matched by author, year and topic); the title given " +
                "for Lang and Lang is that of the arXiv v3 PDF, whose arXiv listing reads 'The " +
                "index formula for the Hecke group H_5'. B. Reznick, Regularity properties of " +
                "the " +
                "Stern enumeration of the rationals, J. Integer Seq. 11 (2008) Art. 08.4.1, " +
                "arXiv:math/0610601 (abstract, and Section 4 in full in text extracted from the " +
                "arXiv PDF): Lemma 4.1 shows that n -> (s(n), s(n+1)) mod d is onto the pairs " +
                "(i, j) mod d with gcd(i, j, d) = 1, by lifting a pair to a coprime pair and " +
                "applying Stern's theorem that every coprime pair occurs, and Theorem 4.7 gives " +
                "equal asymptotic frequencies; this is the analogue of the second theorem at the " +
                "constant 1, and its proof is an instance of the mechanism of the first (reach " +
                "in characteristic zero, choose a lift, reduce). G. Alkauskas and J. Steuding, " +
                "Statistical properties of the Calkin-Wilf tree: real and p-adic distribution, " +
                "arXiv:0801.0054 (abstract page, and the HTML through a page-reading tool, not " +
                "line by line): Section 6 and Theorem 8 show that the classes mod p of the " +
                "Calkin-Wilf tree reach every point of the projective line over F_p with " +
                "limiting frequency 1/(p+1), again only at the constant 1. C. L. Lang and M. L. " +
                "Lang, The commutator subgroup and the index formula of the Hecke group H5, " +
                "arXiv:1401.0775 (abstract, Sections 1 to 2.2, 3.2, 5.3 to 5.5, 6 and the " +
                "references, in text extracted from the arXiv v3 PDF): for the Hecke group H5 " +
                "generated by z -> -1/z and z -> z + lambda with lambda the golden ratio, " +
                "Corollary 6.1 states that the natural map H5 -> SL(2, Z[lambda]/A) is onto if " +
                "and only if the norm of the ideal A is prime to 6, so it is not onto when the " +
                "norm is divisible by 2 or 3; Section 1.2 recalls that for A = (2) the target " +
                "SL(2, Z[lambda]/2) is isomorphic to A5 while the kernel of the map has index 10 " +
                "in H5. The searching assistant infers transitivity on the projective line mod " +
                "pi for primes pi of norm prime to 6, a group-level golden analogue with other " +
                "generators (by the same inference, the right map of this subdivision is not a " +
                "translation); the paper does not state the second theorem. M. Gawron, A note on " +
                "the arithmetic properties of Stern polynomials, arXiv:1401.3553 (abstract, and " +
                "from Section 2 the statements of Theorems 2.1 and 2.2, the proof of Theorem " +
                "2.2, Corollaries 2.3 and 2.5 and Lemma 2.4, in extracted text): the proof of " +
                "Theorem 2.2 reduces modulo 5 to get B_n(-1/2) = B_n(2) = n mod 5, an instance " +
                "of the specialization move for polynomial values, not for reached slopes. A. " +
                "Kontorovich, From Apollonius to Zaremba: local-global phenomena in thin orbits, " +
                "arXiv:1208.5460, Bull. Amer. Math. Soc. 50 (2013), no. 2, 187-228 (read: " +
                "abstract and the strong-approximation passage of Section 2.2): for p " +
                "sufficiently large the reduction of a Zariski-dense semigroup mod q is all of " +
                "SL2(Z/qZ); by the searching assistant's reading this route covers large primes " +
                "only, while the second theorem covers every p, including p = 2 and p = 5. S. " +
                "Morier-Genoud and V. Ovsienko, q-deformed rationals and q-continued fractions, " +
                "Forum Math. Sigma 8 (2020) e13, arXiv:1812.00170 (abstract, contents, Section " +
                "1.4, the proof in Section 4.9 and a remark on enumeration): Proposition 1.8 on " +
                "values at q = -1; by the searching assistant's inference from the formulas, " +
                "their tree coincides with the edge subdivision only at lam = 1 or -1. P. " +
                "Etingof, On q-real and q-complex numbers, arXiv:2508.08440 (abstract and " +
                "Sections 8 to 8.2): Theorem 8.1 on reduction mod m of q-real numbers, with q " +
                "kept as an indeterminate. Read as abstracts only: McConville, Propp and Sagan, " +
                "arXiv:2508.20026; Byakuno, Ren and Yanagawa, arXiv:2603.08439; Miyamoto, " +
                "arXiv:2609.33703; Kogiso, Miyamoto, Ren, Wakui and Yanagawa, arXiv:2403.08446; " +
                "Jouteur, arXiv:2503.02122; Pedon, arXiv:2604.19898; Han, Masuda, Singh and " +
                "Thiel, arXiv:1411.1747; Northshield, An analogue of Stern's sequence for Z[sqrt " +
                "2], J. Integer Seq. 18 (2015) Art. 15.11.6; Northshield, Three analogues of " +
                "Stern's diatomic sequence, arXiv:1503.03433; Singerman and Strudwick, " +
                "arXiv:1803.08851. Known only from a search-engine summary and not opened: " +
                "Bourgain, Gamburd and Sarnak, arXiv:1505.06411; Chan, Lang, Lim and Tan (1994); " +
                "Lang, Lim and Tan (2000); Leutbecher (1967, 1974); papers of Cangul and " +
                "coauthors on Hecke groups; Ivrissimtzis and Singerman (2005); Singerman and " +
                "Strudwick (2016); Leclere and Morier-Genoud, arXiv:2101.02953; a talk abstract " +
                "of Han and coauthors, whose page could not be opened. The works on Stern " +
                "polynomials and generalized Farey trees listed in the Blueprint of EdgeGolden " +
                "were not opened again, except Gawron. Nothing in what was read contradicts " +
                "either theorem.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived, for both theorems; both are proved in this " +
                "repository from frozen theorems, and no novelty is claimed. Within the scope " +
                "read and recorded in the previous paragraph, the specialization theorem was not " +
                "found as a general statement for this subdivision, for Stern polynomials, for " +
                "q-rationals or for parametrized Calkin-Wilf trees; its mechanism is attested in " +
                "instances (Reznick, Lemma 4.1; Gawron, proof of Theorem 2.2). The second " +
                "theorem was not found: its analogue at the constant 1 is attested (Reznick; " +
                "Alkauskas and Steuding), and its group-level golden analogue for the Hecke " +
                "group H5 is attested (Lang and Lang, Corollary 6.1), but the statement for this " +
                "pair of maps, for every p and with the exact vertex set, was not. Several works " +
                "were read only as abstracts or through extracted text, several cited works were " +
                "not opened, and not finding a statement in this scope does not show that none " +
                "exists.")),
            Paragraph(Text(
                "Classification: content. Utility none: both theorems are general statements, " +
                "over every commutative semiring and pair of fields and over every field of " +
                "positive characteristic, not finite computations, enumerations, checkers or " +
                "numeric reductions. Private lemmas and their consumers: the lemma that P_l and " +
                "Q_l do not vanish together at a nonzero constant is consumed by the lemma for a " +
                "word with Q_l(lam) = 0 and by edgeVertex_of_specialization; the lemma for a " +
                "word with Q_l(lam) = 0 and the lemma that with constant 0 every vertex is 0 or " +
                "1 are consumed by edgeVertex_of_specialization; the real root lemma is consumed " +
                "by the hker lemma for X^2 + X - 1 and by the lifting lemma; the hker lemma is " +
                "consumed by the lifting lemma; the integer inverse lemma is consumed by the " +
                "inverse lemma; the product and inverse lemmas are consumed by the forward " +
                "induction; the forward induction and the lifting lemma are consumed by " +
                "edgeVertex_golden_iff_of_charP.")))));
}
