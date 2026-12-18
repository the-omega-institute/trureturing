using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeHalfDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeHalf.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every field, a slope t is a vertex of the edge subdivision with constant 1/2 exactly " +
        "when t * j = 2^k - j for some naturals 0 < j < 2^k and, in characteristic two, t is 0 " +
        "or 1.",
        H("The vertices of an edge at the constant 1/2"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam. " +
                "For lam = 1 they are exactly the positive rationals (the frozen theorem " +
                "edgeVertex_one_iff of EdgeSubdivision); for other constants EdgeSubdivision " +
                "gives necessary conditions only. " +
                "This module answers which slopes are vertices at the constant 1/2, in every " +
                "field.")),
            Paragraph(Text(
                "Why 1/2 is special (hand derivation, not compiled in this repository). Over " +
                "the rationals, in the coordinate x = 1 / (1 + t), at lam = 1/2 the left map " +
                "becomes x -> (x + 1) / 2 " +
                "and the right map becomes x -> x / 2, and the root t = 1 becomes x = 1/2. " +
                "Applying x -> x / 2 or x -> (x + 1) / 2 prepends the binary digit 0 or 1 to the " +
                "expansion of x, and 1/2 has the expansion 0.1; so the orbit of 1/2 consists of " +
                "the finite binary expansions ending in the digit 1, that is the dyadic points " +
                "j / 2^k of the open unit interval, and the vertices are the slopes t with " +
                "1 + t = 2^k / j for 0 < j < 2^k, that is t j = 2^k - j. " +
                "For lam != 0 and lam != 1 in a field of characteristic other than two, the " +
                "nonzero fixed point of the left map is (lam - 1) / lam and the fixed point of " +
                "the right map is lam / (lam - 1); they coincide exactly when (lam - 1)^2 = " +
                "lam^2, that is lam = 1/2, and then both equal -1, where the coordinate x = 1 / " +
                "(1 + t) is undefined. " +
                "At lam = 1/2 the right map is t -> 1 + 2 t and the left map is t -> t / (t + 2), " +
                "with derivative 2 / (t + 2)^2; both maps have multiplier 2 at the common fixed " +
                "point -1.")),
            Describe.Lean(
                DescribeId.Create("edge-half-iff"),
                DeclarationHandle.Create(Module + "edgeVertex_half_iff"),
                H("Classification of the vertices at the constant 1/2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field and t in F. Then t is a vertex for the constant 2^(-1) " +
                        "if and only if (a) there are natural numbers k and j with 0 < j < 2^k " +
                        "and t j = 2^k - j in F, and (b) 2 != 0 in F, or t = 0, or t = 1. " +
                        "When 2 != 0 the condition (b) is true, and the right-hand side is the " +
                        "existence statement (a) alone. " +
                        "In characteristic two the constant 2^(-1) is 0 under the field " +
                        "convention 0^(-1) = 0; the left map is then constantly 0 and the right " +
                        "map constantly 1, so the vertices are 1 and 0.")),
                    Paragraph(Text(
                        "Necessity of each condition (hand derivations, not compiled in this " +
                        "repository; the two examples and the redundancy argument below were " +
                        "also checked by a Lean compilation against this module outside the " +
                        "repository). " +
                        "The bound j < 2^k cannot be dropped: over the rationals t = -1/2 with " +
                        "k = 1 and j = 4 satisfies 0 < j and t j = -2 = 2^k - j, while -1/2 is " +
                        "not a vertex, since at a positive constant every vertex in an ordered " +
                        "field is positive (frozen theorem pos_of_edgeVertex). " +
                        "Condition (b) cannot be dropped: in characteristic two the existence " +
                        "statement (a) holds for every t, with k = 2 and j = 2, since t * 2 = 0 = " +
                        "4 - 2; so in a field of characteristic two with an element t other than " +
                        "0 and 1, such as the field with four elements, (a) holds and t is not a " +
                        "vertex. " +
                        "The condition 0 < j is redundant: the existence statement without it is " +
                        "equivalent to (a) in every field. With j = 0 the equation reads 0 = " +
                        "2^k, which fails when 2 != 0, and when 2 = 0 the statement (a) holds " +
                        "for every t with k = 2 and j = 2. Keeping it changes the strength of " +
                        "neither direction; it records that every vertex has a witness with j " +
                        "positive, which in characteristic zero gives the form " +
                        "t = (2^k - j) / j.")),
                    Paragraph(Text(
                        "Form of the equation. It is written t j = 2^k - j and not t = (2^k - j) " +
                        "/ j. In a field of positive characteristic the natural number j can be " +
                        "0 in the field, and the quotient form would then need a side condition. " +
                        "The value 2^k - j can vanish as well; when 2 != 0, j is then nonzero in " +
                        "the field, since it equals 2^k there, and the equation says t = 0. " +
                        "In characteristic two, 0 is the left child of the root. In odd " +
                        "characteristic p, 0 is a vertex by the theorem, and two one-step " +
                        "computations exhibit it (hand derivation, not compiled in this " +
                        "repository): the right map t -> 1 + 2 t sends -1/2 to 0, and the left " +
                        "map sends -2 to 0, because its denominator 1 + (-2) / 2 vanishes and " +
                        "division by zero gives 0 under the field convention. Both -1/2 and -2 " +
                        "are vertices by the theorem: t j = 2^k - j reads (1 + t) j = 2^k, which " +
                        "is solved by j the residue modulo p of 2^(k+1), respectively of -2^k, " +
                        "and this residue lies strictly between 0 and 2^k once 2^k > p. " +
                        "The parity of j is not restricted: when 2 != 0 an even j can be halved " +
                        "together with k, while in characteristic two the slope 0 has no odd j.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Forward: induction on the vertex, " +
                        "carrying a pair (k, j). The root has (1, 1). The right map t -> 1 + 2 t " +
                        "takes (k, j) to (k + 1, j). For the left map: if 2 = 0 the image is 0 " +
                        "and (2, 2) works; if 2 != 0 then j != 0 in F, and if moreover 2^k + j " +
                        "!= 0 the image is (2^k - j) / (2^k + j) with the pair (k + 1, 2^k + j); " +
                        "if 2^k + j = 0 the denominator 1 + s / 2 vanishes, the image is 0, and " +
                        "the pair (k + 1, 2^k - j) works because 2^(k+1) - (2^k - j) = 2^k + j = " +
                        "0. " +
                        "The second condition comes from the characteristic-two computation: " +
                        "when 2 = 0 every vertex is 0 or 1 (a private lemma). " +
                        "Reverse, for 2 != 0: induction on k. If j < 2^k, t = 1 + 2 s with s j " +
                        "= 2^k - j, a right child. If j = 2^k, t = 1, the root. If j = 2^k + i " +
                        "with 0 < i < 2^k, then t = 1 when i = 0 in F, and otherwise t is the " +
                        "left child of s = (2^k - i) / i. " +
                        "When 2 = 0, t = 1 is the root and t = 0 is the left child of the root. " +
                        "The two directions for the existence statement are private lemmas " +
                        "consumed by this theorem.")),
                    Paragraph(Text(
                        "Relation to EdgeSubdivision. Over the rationals the forward half " +
                        "follows from the frozen theorems pos_of_edgeVertex and " +
                        "edgeVertex_num_add_den: at lam = 1/2, 2 lam.num - lam.den = 0, which " +
                        "every odd integer divides, so t.num + t.den has no odd prime factor and " +
                        "is a power of 2 (hand derivation). " +
                        "The converse, that all these slopes are vertices, and the statement " +
                        "over every field are what this module adds. " +
                        "The corollary over the rationals, t is a vertex at 1/2 if and only if 0 " +
                        "< t and t.num + t.den = 2^k for some k, is a hand derivation and not a " +
                        "declaration: reducing t = (2^k - j) / j gives numerator plus " +
                        "denominator 2^k / gcd(2^k, j). " +
                        "With this theorem, lam = 1/2 is the second nonzero constant with a " +
                        "compiled closed-form classification of the vertices; the other is lam = " +
                        "1 (edgeVertex_one_iff). " +
                        "The degenerate constants have the vertex set {0, 1}: over the " +
                        "rationals at lam = 0 by a private lemma of EdgeSubdivision, and at lam " +
                        "= -1 in every field by a hand derivation (the left map sends 1 to -1 / " +
                        "(1 - 1) = 0 under the division convention, the right map sends 1 to 1 - " +
                        "1 = 0, and 0 is fixed by the left map and sent to 1 by the right map). " +
                        "For positive constants of ordered fields the frozen theorem " +
                        "edgeVertex_iff_exists_iterate of EdgeBackward is an exact criterion " +
                        "that decides each slope by reading it backward to 1; it is a criterion " +
                        "per slope, not a closed form.")),
                    Paragraph(Text(
                        "Over prime fields. For each of the 302 odd primes p below 2000, the " +
                        "vertex set at the constant 1/2 in the field with p elements, computed " +
                        "as the closure of 1 under the two maps, is every element except -1 " +
                        "(exact computation outside the repository, consistent with the " +
                        "theorem). This is also a consequence of the theorem by a hand " +
                        "derivation: t j = 2^k - j reads (1 + t) j = 2^k, which has no solution " +
                        "for t = -1, and for t != -1 is solved by j the residue of 2^k / (1 + t) " +
                        "modulo p, which is nonzero and below 2^k once 2^k > p.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 2^(-1) of the " +
                        "statement as the inverse of the numeral 2. The rejected reading takes " +
                        "the constant 1 instead and fails over the rationals at the slope 2: for " +
                        "the constant 1 the slope 2 = 1 + 1 / 1 is a vertex, while 2 j = 2^k - " +
                        "j, that is 3 j = 2^k, has no solution in natural numbers (compiled in " +
                        "the registration of this theorem)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Literature. Stance: repo-derived. The content compiled in this module is the " +
                "classification over every field; the conjugacy with x -> x / 2 and x -> (x + " +
                "1) / 2 is a hand derivation used as explanation. No source stating the " +
                "classification was found in the scope below; no novelty is claimed, and not " +
                "finding a statement in this scope does not show that none exists. " +
                "Scope, with the extent read for each work. Mansour and Shattuck, Two further " +
                "generalizations of the Calkin-Wilf tree, J. Combinatorics 2 (2011) 507-524: " +
                "Sections 1 and 2 read in the text extracted from the publisher's PDF, and a " +
                "word search of the whole text: no occurrence of dyadic, and binary expansion " +
                "occurs only inside hyperbinary expansion, the subject of the paper; " +
                "Definition 2.1 there gives the (p, q)-Calkin-Wilf tree with root 1/p " +
                "in which a vertex a/b has the children pa / (pqa + b) and (pqa + b) / (pb), " +
                "that is x -> p x / (1 + p q x) and x -> q x + 1/p, for p and q indeterminates " +
                "or positive reals, and Section 2 states no vertex classification for " +
                "numerical parameters; for the case p = 1, called there the q-Calkin-Wilf " +
                "tree, and q a positive integer, Theorem 2.9 says that the entries are " +
                "distinct positive rational numbers in lowest terms, and the remark after it " +
                "notes that for q > 1 not every positive rational appears. " +
                "Klavzar, Milutinovic and Petr, Stern polynomials, Adv. in Appl. Math. 39 " +
                "(2007) 86-95: see the paragraph on Stern polynomials below. " +
                "Bates and Mansour, The q-Calkin-Wilf tree, J. Combin. Theory Ser. A 118 " +
                "(2011) 1143-1151: abstract only, as given by search results. " +
                "Nathanson, A forest of linear fractional transformations, arXiv:1401.0012, " +
                "and Free monoids and forests of rational numbers, arXiv:1406.2054: abstracts " +
                "only. Han, Masuda, Singh and Thiel, The (u,v)-Calkin-Wilf forest, " +
                "arXiv:1411.1747: abstract only. Langeveld and Ralston, On a tree of rational " +
                "functions related to continued fractions, arXiv:2512.11595: abstract only. " +
                "Web searches for the orbit of 1/2 under x -> x / 2 and x -> (x + 1) / 2 and " +
                "for a classification of a Calkin-Wilf type tree by dyadic points returned no " +
                "source stating either. Within the extent read, none of these works states " +
                "the classification of this module or the conjugacy above.")),
            Paragraph(Text(
                "Relation to the (p, q)-Calkin-Wilf tree (hand derivation, not compiled in " +
                "this repository). For nonzero p and q, the fixed points of x -> p x / (1 + p q " +
                "x) are 0 and (p - 1) / (p q), and for q != 1 the finite fixed point of x -> q " +
                "x + 1/p is 1 / (p (1 - q)); the two maps share a fixed point exactly when p (1 " +
                "- q) = 1, the shared point is then x = 1, and there the right map has " +
                "multiplier q and the left map has multiplier p / (1 + p q)^2 = 1/p = 1 - q. " +
                "A conjugation by a Moebius map sends a common fixed point to a common fixed " +
                "point and preserves multipliers. At lam = 1/2 the two maps t -> t / (t + 2) " +
                "and t -> 1 + 2 t have the single common fixed point -1 (their other fixed " +
                "points are 0 and infinity), where both have multiplier 2. A Moebius " +
                "conjugacy onto a (p, q) pair, in either order of the two maps, would need q = " +
                "2 and 1 - q = 2, which is impossible for real or complex parameters. So the " +
                "pair at lam = 1/2 is not Moebius-conjugate to any pair of that family; this " +
                "agrees with the Blueprint of EdgeBackward, which records, as an exact " +
                "symbolic computation not compiled in the repository, that the Moebius map " +
                "conjugating the two families at p = 1/lam, q = lam is constant at lam = 1/2. " +
                "The inverse maps are related: conjugation by t -> -t takes t -> t / (t + 2) " +
                "and t -> 1 + 2 t to y -> y / (2 - y) and y -> 2 y - 1, which are the inverses " +
                "of the two maps x -> 2 x / (1 + x) and x -> (x + 1) / 2 of the pair (p, q) = " +
                "(2, 1/2).")),
            Paragraph(Text(
                "Relation to Stern polynomials (hand derivation, not compiled in this " +
                "repository). The Stern polynomials of Klavzar, Milutinovic and Petr, Stern " +
                "polynomials, Adv. in Appl. Math. 39 (2007) 86-95, are defined by B_0 = 0, " +
                "B_1 = 1, B_(2n) = x B_n and B_(2n+1) = B_n + B_(n+1); the introduction of " +
                "that paper notes that B_n(2) = n. They satisfy B_(2^m + k) = B_(2^m - k) + x " +
                "B_k for 0 <= k <= 2^m, by induction on m with the cases k even and k odd. " +
                "Over the rationals, for lam > 0 and mu = 1 / lam, the left map is t -> t / " +
                "(mu + t) and the right map is t -> 1 + mu t; by the identity they send " +
                "B_a(mu) / B_b(mu), with a and b odd and a + b = 2^m, to B_a(mu) / B_(a + " +
                "2b)(mu) and to B_(2a + b)(mu) / B_b(mu). Hence the slopes reached from 1 in " +
                "n steps are the B_a(mu) / B_b(mu) with a and b odd and a + b = 2^(n+1), and " +
                "every such pair occurs: a pair with a < b comes by a left step from (a, (b - " +
                "a) / 2), and a pair with a > b by a right step from ((a - b) / 2, b). " +
                "At lam = 1/2, mu = 2 and the value B_n(2) = n turns " +
                "this into the slopes a / b with a and b odd and a + b a power of two, which " +
                "is the classification of this module over the rationals, with j = b. " +
                "The whole text of that paper was read, extracted from a scan of the published " +
                "article; it states neither the identity above nor the identification of the " +
                "edge subdivision with these ratios, and its closest statement is Lemma 7, a " +
                "recurrence reflected around 2^k for the coefficient of t in B_(2n-1). " +
                "The identity and the " +
                "identification were checked by exact computation outside the repository, for " +
                "m <= 8 and for all words of length at most 10.")),
            Paragraph(Text(
                "Private lemmas and their consumers: the forward existence lemma, the reverse " +
                "lemma for 2 != 0 and the characteristic-two lemma that every vertex is 0 or 1 " +
                "are each consumed by the classification theorem.")))));
}
