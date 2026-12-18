using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeWordPairDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeWordPair.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A word l in left and right steps of the edge subdivision gives a pair (P_l, Q_l) of polynomials over a semiring, with (P, Q) -> (X P, Q + X P) for a left step and (P, Q) -> (X Q + P, X Q) for a right step, the head acting last; exchanging the steps swaps the pair; in every field, for every constant lam, a slope t is a vertex exactly when Q_l(lam) != 0 and t Q_l(lam) = P_l(lam) for some word l; both polynomials have degree at most the length n of l and coefficient 1 at X^n, at a root x of x + 1 = 0 the pair of values is (1, 1), (x, 0) or (0, x), and their reflections at degree n sum to 2^(n+1) at 2; over a commutative ring, a divisor M of a Q_l - b P_l has M(-1) dividing a - b, a or b, M = 0 only when a = b, and, when its leading coefficient is a non-zero-divisor, that coefficient divides a - b, its degree is at most n when a != b, and its reverse at 2 divides 2^(n+1) a - (a + b) times the reflection of P_l at 2.",
        H("Polynomial pairs of edge subdivision words"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) are " +
                "generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam, in a field with the convention x / 0 = 0. The " +
                "question is which slopes are vertices when the constant lam is not rational, for " +
                "example an algebraic number, and how the frozen congruences for rational " +
                "constants generalise. This module reads a path of left and right steps as a pair " +
                "of polynomials whose ratio at lam is the vertex, and turns that bridge into a " +
                "sieve on divisors at three points: the leading coefficient, the value at -1 and " +
                "the reverse at 2.")),
            Paragraph(Text(
                "Relation between the statements. The swap symmetry is a helper whose consumer is " +
                "the bridge (the left step that divides by 0). The bridge holds in every field, " +
                "for every constant, including lam = 0 and the steps that divide by 0, with " +
                "coefficients in any commutative semiring R; R is explicit because its consumer " +
                "takes the words directly in A[X]. The degree bound, the values at a root of x + " +
                "1 = 0 and the sum of the reflections at 2 hold over every semiring, commutative " +
                "or not, and have as consumer the divisor theorem, whose three groups of " +
                "conclusions each use their own hypotheses.")),
            Describe.Lean(
                DescribeId.Create("edge-word-pair"),
                DeclarationHandle.Create(Module + "edgePair"),
                H("The polynomial pair of a word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a word l of booleans, edgePair l = (P_l, Q_l) is a pair of polynomials over " +
                        "a semiring R: the empty word gives (1, 1); a left step (true) sends (P, Q) to (X " +
                        "P, Q + X P) and a right step (false) to (X Q + P, X Q), and the head of the word " +
                        "acts last. At a constant lam the left step sends the ratio s = P(lam) / Q(lam) " +
                        "to lam s / (1 + lam s) and the right step to 1 + s / lam, whenever the " +
                        "denominators involved are nonzero (hand derivation; the compiled statement is " +
                        "the bridge below)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-swap"),
                DeclarationHandle.Create(Module + "edgePair_map_not"),
                H("Exchanging the steps swaps the pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every word l over every semiring, the pair of the word with every step " +
                        "exchanged is the pair of l with its two components swapped.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Induction on the word; the two recurrences " +
                        "become each other after the swap, up to commutativity of addition.")),
                    Paragraph(Text(
                        "Registration. The registration reads the argument l.map not of the left side; " +
                        "reading l instead fails at l = [true], whose pair (X, 1 + X) is not its own swap " +
                        "(compiled in the registration of this theorem, over the rationals)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-bridge"),
                DeclarationHandle.Create(Module + "edgeVertex_iff_exists_edgePair"),
                H("Vertices are values of word pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field, lam and t in F, and R a commutative semiring with an algebra " +
                        "map to F. Then t is a vertex of the constant lam exactly when there is a word l " +
                        "with Q_l(lam) != 0 and t Q_l(lam) = P_l(lam).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Forward, by induction on the vertex, writing p " +
                        "= P_l(lam), q = Q_l(lam) with q != 0 and t q = p. The root takes the empty word. " +
                        "A left step with 1 + lam t != 0 takes true :: l, whose second value q + lam p = " +
                        "q (1 + lam t) is nonzero. A left step with 1 + lam t = 0 gives the vertex 0; it " +
                        "takes false :: (l with the steps exchanged), whose values are (lam p + q, lam p) " +
                        "by the swap symmetry, and lam p = lam t q = -q != 0. A right step with lam != 0 " +
                        "takes false :: l, with second value lam q != 0; with lam = 0 the new vertex is 1 " +
                        "+ t / 0 = 1 and takes the empty word. Backward, by induction on the word for " +
                        "every t. For true :: l with q != 0 the ratio s = p / q is a vertex by induction, " +
                        "1 + lam s = (q + lam p) / q != 0, and t = lam s / (1 + lam s); with q = 0 the " +
                        "equation t (lam p) = lam p and lam p != 0 give t = 1. For false :: l, lam q != 0 " +
                        "and t = 1 + (p / q) / lam.")),
                    Paragraph(Text(
                        "Necessity of Q_l(lam) != 0. It cannot be dropped: at lam = 0 the word [false, " +
                        "true] has both polynomials X (1 + X) and X (1 + X) + X vanishing at 0, so t * 0 " +
                        "= 0 holds for every t, while the vertices of the constant 0 are 1 and 0; so t = " +
                        "2 would be a vertex (compiled in the registration of this theorem, over the " +
                        "rationals). Both polynomials of a word vanish together at lam only for lam = 0 " +
                        "(hand derivation, not compiled).")),
                    Paragraph(Text(
                        "Registration. The registration reads the condition Q_l(lam) != 0 as the truth " +
                        "value of a != 0 at a = Q_l(lam); the reading that is always true fails by the " +
                        "example above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-degree"),
                DeclarationHandle.Create(Module + "edgePair_natDegree_le_and_coeff"),
                H("Degree and top coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every word l of length n over every semiring, both P_l and Q_l have degree " +
                        "at most n and coefficient 1 at X^n.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Induction on the word, coefficientwise: " +
                        "multiplication by X shifts the coefficient at n to n + 1, and the other summand " +
                        "has degree at most n, so its coefficient at n + 1 is 0.")),
                    Paragraph(Text(
                        "Form. The statement is written as degree at most n with coefficient 1 at X^n, " +
                        "not as monic of degree n: the latter fails over the zero ring, and over a " +
                        "nontrivial semiring the two forms are equivalent (hand derivation).")),
                    Paragraph(Text(
                        "Registration. The registration reads the index l.length of the coefficient of " +
                        "the first polynomial; the index 0 fails at l = [true], whose first polynomial X " +
                        "has constant coefficient 0 (compiled in the registration of this theorem, over " +
                        "the rationals)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-minus-one"),
                DeclarationHandle.Create(Module + "edgePair_eval_of_add_one_eq_zero"),
                H("Values at a root of x + 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In every semiring, at an element x with x + 1 = 0, the pair of values of every " +
                        "word is (1, 1), (x, 0) or (0, x). The semiring need not be commutative and has " +
                        "no subtraction.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). First x x = 1, since x x = x x + (x + 1) = x (x " +
                        "+ 1) + 1. Evaluating X p at x gives p(x) x. A left step exchanges (1, 1) and (x, " +
                        "0) and fixes (0, x); a right step exchanges (1, 1) and (0, x) and fixes (x, 0), " +
                        "so the three pairs are permuted by the two transpositions that generate the " +
                        "symmetric group on three letters. Which of the three pairs a word reaches is " +
                        "determined by its image in that group; the statement does not record it, since " +
                        "there is no closed form without a new definition and it has no consumer.")),
                    Paragraph(Text(
                        "Necessity of x + 1 = 0. It cannot be dropped: at x = 1 the word [true] has the " +
                        "values (1, 2), none of the three pairs (compiled in the registration of this " +
                        "theorem, over the rationals).")),
                    Paragraph(Text(
                        "Registration. The registration reads the hypothesis x + 1 = 0 as its truth value " +
                        "at x; the reading that is always true fails by the example above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-half"),
                DeclarationHandle.Create(Module + "edgePair_reflect_eval_two"),
                H("The sum of the reflections at 2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every word l of length n over every semiring, the reflections of P_l and Q_l " +
                        "at degree n, evaluated at 2, sum to 2^(n+1). When 2 x = 1 in a ring, multiplying " +
                        "by x^n gives P_l(x) + Q_l(x) = 2 (hand derivation, not compiled); the statement " +
                        "is written with the reflection so that it carries information over rings without " +
                        "1/2, such as the integers, where the sieve is used.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Induction on the word. For a polynomial p of " +
                        "degree at most n, the reflection of X p at n + 1 is the reflection of p at n, " +
                        "and the reflection of p at n + 1 is the reflection of p at n times X (both by " +
                        "reflect_mul of Mathlib, with the degree bound above). So both steps double the " +
                        "sum.")),
                    Paragraph(Text(
                        "Registration. The registration reads the evaluation of the first reflection as " +
                        "the map p -> p(2); the map p -> p(1) fails at l = [false], where the first " +
                        "reflection 1 + X gives 2 at 1, the second reflection 1 gives 1 at 2, and 2 + 1 " +
                        "!= 4 (compiled in the registration of this theorem, over the rationals)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-sieve"),
                DeclarationHandle.Create(Module + "dvd_of_dvd_edgePair"),
                H("Divisors of a Q_l - b P_l"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be a commutative ring, a and b in A, l a word of length n, and M a " +
                        "polynomial over A dividing N = C a Q_l - C b P_l. Then M(-1) divides a - b, a or " +
                        "b; M = 0 only when a = b; and when the leading coefficient of M is a " +
                        "non-zero-divisor, it divides a - b, the degree of M is at most n when a != b, " +
                        "and the reverse of M at 2 divides 2^(n+1) a - (a + b) times the reflection of " +
                        "P_l at degree n, evaluated at 2.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Three readings of N: it has degree at most n " +
                        "and coefficient a - b at X^n (degree bound); its value at -1 is a - b, b or -a " +
                        "(values at a root of x + 1); and its reflection at n, evaluated at 2, is 2^(n+1) " +
                        "a - (a + b) times the reflection of P_l at 2 (sum of the reflections). Write N = " +
                        "M K. Evaluation at -1 is multiplicative, which gives the first conclusion for " +
                        "every divisor. If M = 0 then N = 0 and its coefficient at X^n gives a = b. If " +
                        "the leading coefficient of M is a non-zero-divisor and K != 0, the product of " +
                        "the leading coefficients is nonzero, so the degree of N is deg M + deg K <= n; " +
                        "the coefficient of N at X^n is the leading coefficient of M times the " +
                        "coefficient of K at n - deg M (coeff_mul_add_eq_of_natDegree_le of Mathlib), and " +
                        "the reflection of N at n is the reverse of M times the reflection of K at n - " +
                        "deg M (reflect_mul of Mathlib). If K = 0 then N = 0, a = b, and all three " +
                        "conclusions hold trivially.")),
                    Paragraph(Text(
                        "Necessity of the regular leading coefficient. It cannot be dropped: over the " +
                        "integers modulo 4, with l the empty word, a = 1, b = 0 and M = 2 X + 1, the " +
                        "square M M = 1 shows that M divides 1 = C a * 1 - C b * 1, while the leading " +
                        "coefficient 2 does not divide a - b = 1 (compiled in the registration of this " +
                        "theorem). In the same example the degree 1 exceeds the word length 0, and the " +
                        "reverse X + 2 of M is 0 at 2, which does not divide 2 * 1 - 1 * 1 = 1 (exact " +
                        "computation, not compiled in this repository). Over a domain the hypothesis " +
                        "reduces to M != 0. The conclusion at -1 holds for every divisor, and the " +
                        "conclusion for M = 0 uses only the degree bound.")),
                    Paragraph(Text(
                        "Strength. Two stronger forms of the last two groups hold and were compiled in a " +
                        "draft outside this repository; they are not declarations of this module. First, " +
                        "N = 0 exactly when a = b and either l is empty or a = 0, so M = 0 gives a = b " +
                        "together with l empty or a = 0. Second, when the leading coefficient of M is a " +
                        "non-zero-divisor, the degree of M is at most n whenever N != 0, a weaker " +
                        "hypothesis than a != b. The form a != b is the one read by the sieve on vertices " +
                        "below, where a = b means the vertex 1.")),
                    Paragraph(Text(
                        "Form. The last conclusion keeps the value of the reflection of P_l at 2, which " +
                        "is known to anyone who knows the word, instead of only its consequence that a " +
                        "common factor of the reverse of M at 2 and a + b divides 2^(n+1) a. There is no " +
                        "sieve at 0: the constant terms of P_l and Q_l are 0 or 1, and both can be 0 (the " +
                        "bridge example above), so the constant term of N can be 0.")),
                    Paragraph(Text(
                        "Registration. The registration reads the hypothesis on the leading coefficient " +
                        "as the truth value of c in nonZeroDivisors A at c = M.leadingCoeff; the reading " +
                        "that is always true fails by the example above."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The sieve on vertices (hand derivation, not a declaration). Let A be a domain, F " +
                "a field, lam in F, and M in A[X] such that M divides every polynomial over A " +
                "that vanishes at lam: for A = the integers and lam algebraic, the primitive " +
                "minimal polynomial; for lam transcendental, M = 0. If t is a vertex with t b = a " +
                "for a, b in A and b nonzero in F, the bridge gives a word l, the polynomial a " +
                "Q_l - b P_l vanishes at lam, so M divides it, and the divisor theorem gives: the " +
                "leading coefficient of M divides a - b; M(-1) divides a - b, a or b; a common " +
                "factor of the reverse of M at 2 and a + b divides 2^(n+1) a; when a != b the " +
                "degree of M is at most the length of the word, so a rational vertex other than 1 " +
                "lies at depth at least deg M; and when M = 0 the only rational vertex is 1.")),
            Paragraph(Text(
                "Readings for rational constants (hand derivation). For lam in the rationals and " +
                "M = lam.den X - lam.num the leading coefficient is lam.den, M(-1) = -(lam.num + " +
                "lam.den), and the reverse of M at 2 is lam.den - 2 lam.num. With t = t.num / " +
                "t.den the three conclusions read: lam.den divides t.num - t.den, the frozen " +
                "theorem edgeVertex_num_den of EdgeSubdivision; lam.num + lam.den divides t.num - " +
                "t.den, t.num or t.den, which is new; and an odd common factor of lam.den - 2 " +
                "lam.num and t.num + t.den divides 2^(n+1) t.num, hence t.num since it is odd, " +
                "hence also t.den, so it is a unit because t.num / t.den is in lowest terms; this " +
                "is the content of the frozen theorem edgeVertex_num_add_den. These readings need " +
                "the fact that a polynomial over the integers vanishing at lam is divisible by " +
                "lam.den X - lam.num (Gauss's lemma), which is not delivered here.")),
            Paragraph(Text(
                "Not in this delivery: a vertex-level corollary combining the bridge and the " +
                "divisor theorem with the hypothesis that M generates the polynomials vanishing " +
                "at lam (it has no consumer); invariance of the vertex set under t -> 1 / t; " +
                "uniqueness of the word for 0 < lam; the complete classification at lam = 1/2; " +
                "and the reduction of the sieve to residue fields.")),
            Paragraph(Text(
                "Literature. The statements are derived in this repository (repo-derived). For " +
                "lam = 1 the two maps are those of the Calkin-Wilf tree. The parametrised " +
                "families of Calkin-Wilf trees were examined for the module EdgeBackward, with " +
                "the extent read for each work recorded in its Blueprint: Bates and Mansour, The " +
                "q-Calkin-Wilf tree, J. Combin. Theory Ser. A 118 (2011), abstract and snippets; " +
                "Mansour and Shattuck, Two further generalizations of the Calkin-Wilf tree, J. " +
                "Combinatorics 2 (2011) 507-524, the Introduction, Section 2 and the start of " +
                "Section 3; Mansour and Shattuck, arXiv:1503.03949, abstract and introduction; " +
                "Han, Masuda, Singh and Thiel, The (u,v)-Calkin-Wilf forest, arXiv:1411.1747, and " +
                "Han et al., arXiv:1503.05263, read through a summary by a fetch tool; Nathanson, " +
                "arXiv:1406.2054, read through a summary with Theorem 1 and Section 4 read " +
                "verbatim; Nathanson, arXiv:1401.0012, and McConville, Propp and Sagan, " +
                "arXiv:2508.20026, abstracts only. The maps there are unimodular or, for lam != 0 " +
                "and lam != 1/2, conjugate to the two maps of this module by a fractional linear " +
                "transformation. Within that recorded extent no sieve at the three points leading " +
                "coefficient, -1 and 1/2 is stated; no further reading was done for this module. " +
                "Not finding a statement does not show that none exists; no novelty is claimed.")),
            Paragraph(Text(
                "Private lemmas: none. Classification of the statements: the bridge, the values " +
                "at a root of x + 1, the sum of the reflections at 2 and the divisor theorem " +
                "carry new content; the swap symmetry is a helper consumed by the bridge, and the " +
                "degree bound is consumed by the sum of the reflections and by the divisor " +
                "theorem.")))));
}
