using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeWordPairDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeWordPair.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A word l in left and right steps of the edge subdivision gives a pair (P_l, Q_l) of polynomials over a semiring, with (P, Q) -> (X P, Q + X P) for a left step and (P, Q) -> (X Q + P, X Q) for a right step, the head acting last; exchanging the steps swaps the pair; in every field, for every constant lam, a slope t is a vertex exactly when Q_l(lam) != 0 and t Q_l(lam) = P_l(lam) for some word l; both polynomials have degree at most the length n of l and coefficient 1 at X^n, at a root x of x + 1 = 0 the pair of values is (1, 1), (x, 0) or (0, x), and their reflections at degree n sum to 2^(n+1) at 2; over a ring, N = a Q_l - b P_l is zero exactly when a = b and either l is empty or a = 0; over a commutative ring, a divisor M of N has M(-1) dividing a - b, b or a according as the values of (P_l, Q_l) at -1 are (1, 1), (-1, 0) or (0, -1) and, when its leading coefficient is a non-zero-divisor, that coefficient divides a - b, its degree is at most n when N != 0 and less than n when moreover a = b, and its reverse at 2 divides 2^(n+1) a - (a + b) times the reflection of P_l at 2.",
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
                "or not, and have as consumer the divisor theorem, whose two groups of " +
                "conclusions each use their own hypotheses. The zero criterion characterises when " +
                "the polynomial a Q_l - b P_l read by the divisor theorem is zero; it is an " +
                "independent equivalence, neither a consequence of the divisor theorem nor " +
                "implying it.")),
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
                        "2 would be a vertex (checked in Lean in a file outside this repository, over the " +
                        "rationals). Both polynomials of a word vanish together at lam only for lam = 0 " +
                        "(hand derivation, not compiled).")),
                    Paragraph(Text(
                        "Registration. The registration reads the polynomial Q_l of the condition " +
                        "Q_l(lam) != 0 as the second projection of the pair (P_l, Q_l). The first " +
                        "projection fails at lam = 0 over the rationals: the left map sends the root 1 to " +
                        "0, so 0 is a vertex, while no word has P_l(0) != 0 and 0 * Q_l(0) = P_l(0) " +
                        "(compiled in the registration of this theorem)."))),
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
                        "Literature. Through the identification with Stern polynomials described in " +
                        "the literature paragraph below, the coefficient 1 at X^n reads as the constant " +
                        "term 1 of B_a for odd a, the case i = 1 of Ulas and Ulas, Theorem 5.1(1): B_n(t) " +
                        "is congruent to i modulo t exactly when n is congruent to i modulo 2. The degree " +
                        "bound and the statement over semirings are proved here.")),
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
                        "symmetric group on three letters. Which of the three pairs a word " +
                        "reaches is determined by its image in that group. The statement does " +
                        "not record it: over a general semiring there is no closed form without " +
                        "a new definition, and it has no consumer. Over the integers the case " +
                        "can be read off from the reflections at 2: 3 divides the reflection of " +
                        "Q_l at 2 in the case (-1, 0), that of P_l in the case (0, -1), and " +
                        "neither in the case (1, 1), because 3 divides p(2) - p(-1) for every " +
                        "integer polynomial p and the reflection of F at degree n takes the " +
                        "value (-1)^n F(-1) at -1 (hand derivation).")),
                    Paragraph(Text(
                        "Necessity of x + 1 = 0. It cannot be dropped: at x = 0 the word [true] has the " +
                        "values (0, 1), which is neither (1, 1) nor (x, 0) = (0, x) = (0, 0) (compiled in " +
                        "the registration of this theorem, over the rationals).")),
                    Paragraph(Text(
                        "Registration. The registration reads the term x + 1 of the hypothesis x + 1 = 0 " +
                        "as the function x -> x + 1; the function x -> x fails by the example above, " +
                        "where the hypothesis becomes x = 0.")),
                    Paragraph(Text(
                        "Converse over rings (a sentence, not a declaration). Over a ring, if every word " +
                        "has its pair of values at x among (1, 1), (x, 0) and (0, x), then x + 1 = 0, " +
                        "already from the word [true], whose pair of values is (x, 1 + x) (checked in " +
                        "Lean in a file outside this repository, over commutative rings). Over semirings " +
                        "the converse fails: in a semiring with 1 + 1 = 1 and x = 1 every pair of values " +
                        "is (1, 1) (hand derivation). So over rings x + 1 = 0 is necessary.")),
                    Paragraph(Text(
                        "Literature. Through the identification with Stern polynomials described in " +
                        "the literature paragraph below, the statement at x = -1 over the integers " +
                        "corresponds to Ulas and Ulas, Theorem 5.1(2): for i in {-1, 0, 1}, B_n(t) is " +
                        "congruent to i modulo t + 1 exactly when n is congruent to i modulo 3; " +
                        "reflection at degree n multiplies the value at -1 by (-1)^n (hand derivation). " +
                        "That theorem also determines which of the three pairs occurs. The statement " +
                        "over every semiring at every root of x + 1 = 0 is proved here."))),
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
                        "!= 4 (compiled in the registration of this theorem, over the rationals).")),
                    Paragraph(Text(
                        "Literature. Through the identification with Stern polynomials described in " +
                        "the literature paragraph below, the reflections of P_l and Q_l are B_a and B_b " +
                        "with a + b = 2^(n+1), so the statement is B_n(2) = n together with a + b = " +
                        "2^(n+1). The value B_n(2) = n is stated in the introduction of Klavzar, " +
                        "Milutinovic and Petr, and is Theorem 5.1(3) of Ulas and Ulas: B_n(t) is " +
                        "congruent to n modulo t - 2. The statement over every semiring is proved here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-word-pair-zero"),
                DeclarationHandle.Create(Module + "edgePair_sub_eq_zero_iff"),
                H("When a Q_l - b P_l is zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be a ring, a and b in A and l a word. Then N = C a Q_l - C b P_l is the " +
                        "zero polynomial exactly when a = b and either l is empty or a = 0. The " +
                        "statement holds over every ring (commutativity is not used).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). If N = 0, its coefficient at X^n, where n is " +
                        "the length of l, is a - b by the degree bound, so a = b. If moreover l = c :: l' " +
                        "with pair (P', Q') for l', then N = C a (Q_l - P_l), and Q_l - P_l is Q' for c a " +
                        "left step and -P' for c a right step; both have coefficient 1 or -1 at X^(n-1) " +
                        "by the degree bound, so a = 0. Conversely, the empty word gives N = C a - C a = " +
                        "0, and a = b = 0 gives N = 0.")),
                    Paragraph(Text(
                        "Necessity. Both alternatives of the right side occur: l empty with a = b = 1, and l = [true] " +
                        "with a = b = 0 (checked in Lean in a file outside this repository, over the " +
                        "integers).")),
                    Paragraph(Text(
                        "Registration. The registration reads the polynomial Q_l multiplied by C a as the " +
                        "second projection of the pair (P_l, Q_l). The first projection fails over the " +
                        "rationals at a = b = 1 and l = [true]: then C 1 X - C 1 X = 0, while [true] is " +
                        "not empty and 1 != 0 (compiled in the registration of this theorem)."))),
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
                        "polynomial over A dividing N = C a Q_l - C b P_l. Then the pair of values of " +
                        "(P_l, Q_l) at -1 is (1, 1), (-1, 0) or (0, -1), and M(-1) divides a - b, b or a " +
                        "respectively. When the leading coefficient of M is a non-zero-divisor, it divides a - b; " +
                        "when moreover N != 0, the degree of M is at most n, and less than n when a = b; " +
                        "and the reverse of M at 2 divides 2^(n+1) a - (a + b) times the reflection of " +
                        "P_l at degree n, evaluated at 2.")),
                    Paragraph(Text(
                        "Consequences. With the zero criterion this contains two further statements (both " +
                        "compiled in a check file outside this repository from the two theorems alone). " +
                        "If M = 0, then N = 0, so a = b by the zero criterion. If a != b, then N != 0 by " +
                        "the zero criterion, so the degree of M is at most n. Dropping the value pairs " +
                        "gives the weaker conclusion that M(-1) divides a - b, a or b (compiled in the " +
                        "same check file).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Three readings of N: it has degree at most n " +
                        "and coefficient a - b at X^n (degree bound); its value at -1 is a - b, b or -a " +
                        "according to the pair of values of the word at -1 (values at a root of x + 1); " +
                        "and its reflection at n, evaluated at 2, is 2^(n+1) " +
                        "a - (a + b) times the reflection of P_l at 2 (sum of the reflections). Write N = " +
                        "M K. M(-1) divides N(-1) (eval_dvd of Mathlib), which gives the first " +
                        "conclusion for every divisor, together with the pair of values. If the leading coefficient of M is a non-zero-divisor and K != 0, " +
                        "the product of the leading coefficients is nonzero, so deg M + deg K = deg N <= " +
                        "n; the coefficient of N at X^n is the leading coefficient of M times the " +
                        "coefficient of K at n - deg M (coeff_mul_add_eq_of_natDegree_le of Mathlib), and " +
                        "the reflection of N at n is the reverse of M times the reflection of K at n - " +
                        "deg M (reflect_mul of Mathlib). When a = b and N != 0, N = C a (Q_l - P_l) and " +
                        "the word is not empty; for l = c :: l' the difference Q_l - P_l is the second " +
                        "polynomial of l' or minus its first, of degree at most n - 1, so deg M <= deg N " +
                        "< n. If K = 0 then N = 0, a = b, the degree clause is vacuous and the other " +
                        "conclusions hold trivially.")),
                    Paragraph(Text(
                        "Necessity of the regular leading coefficient. It cannot be dropped: over the " +
                        "integers modulo 4, with l the empty word, a = 1, b = 0 and M = 2 X + 1, the " +
                        "square M M = 1 shows that M divides N = C a * 1 - C b * 1 = 1, while the leading " +
                        "coefficient 2 does not divide a - b = 1 (compiled in the registration of this " +
                        "theorem). In the same example N = 1 != 0 and the degree 1 exceeds the word " +
                        "length 0, and the reverse X + 2 of M is 0 at 2, which does not divide 2 * 1 - 1 " +
                        "* 1 = 1 (checked in Lean in a file outside this repository, except the value 2 * " +
                        "1 - 1 * 1 = 1 of the right side, which is a hand computation). Over a domain the " +
                        "hypothesis reduces to M != 0. The conclusion at -1 holds for every divisor.")),
                    Paragraph(Text(
                        "Necessity of N != 0 in the degree clause. It cannot be dropped: for the empty " +
                        "word and a = b, N = 0 is divisible by every M, for example by X^5 over the " +
                        "integers, with leading coefficient 1 and degree 5 > 0 (checked in Lean in a file " +
                        "outside this repository).")),
                    Paragraph(Text(
                        "The bounds are attained (checked in Lean in a file outside this repository, over " +
                        "the integers). For l = [true], a = 1 and b = 0, N = 1 + X, and M = 1 + X has " +
                        "degree 1 = n. For l = [true, true] and a = b = 1, N = 1 + X, and M = 1 + X has " +
                        "degree 1 = n - 1.")),
                    Paragraph(Text(
                        "Form. The degree clause is stated under N != 0, not under a != b: by the zero " +
                        "criterion a != b implies N != 0, and the converse fails for a = b != 0 and a " +
                        "nonempty word. The conclusion at -1 keeps the case of the values at a root of x " +
                        "+ 1 for the word, as the last conclusion keeps the value of the reflection at 2. " +
                        "This is stronger than the bare disjunction, even together with the values at a " +
                        "root of x + 1: over the integers, l = [false] has the pair of values (0, -1) at " +
                        "-1, and for a = 1, b = 3 the tied form gives that M(-1) divides 1, while the " +
                        "bare disjunction also allows M(-1) = 2 or -2, since 2 divides a - b (hand " +
                        "computation; the value pair is checked in Lean in a file outside this " +
                        "repository). The strict bound for a = b also follows from the non-strict bound " +
                        "applied to the tail word: for a = b and l = c :: l', a Q_l - a P_l is a Q_l' " +
                        "after a left step and -a P_l' after a right step; the same substitution gives " +
                        "that the leading coefficient of M divides a when a = b and the word is not " +
                        "empty (hand derivation). The last conclusion keeps the value of the reflection of P_l at " +
                        "2, which is known to anyone who knows the word, instead of only its consequence " +
                        "that a common factor of the reverse of M at 2 and a + b divides 2^(n+1) a. There " +
                        "is no sieve at 0: the constant terms of P_l and Q_l are 0 or 1, and both can be " +
                        "0 (the bridge example above), so the constant term of N can be 0.")),
                    Paragraph(Text(
                        "Registration. The registration reads the leading coefficient in the hypothesis " +
                        "M.leadingCoeff in nonZeroDivisors A as the function M -> M.leadingCoeff; the " +
                        "constant 1, which is always a non-zero-divisor, fails by the example over the " +
                        "integers modulo 4 above."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The sieve on vertices (hand derivation, not a declaration). Let A be a domain, F " +
                "a field with an algebra map from A, lam in F, and M in A[X] such that M divides " +
                "every polynomial over A that vanishes at lam: for A = the integers and lam " +
                "algebraic, the primitive minimal polynomial; for lam transcendental, M = 0. Let " +
                "t be a vertex with t b = a for a, b in A and b nonzero in F. The bridge gives a " +
                "word l of length n with Q_l(lam) != 0 and t Q_l(lam) = P_l(lam), so N = a Q_l - " +
                "b P_l vanishes at lam and M divides N. Since b != 0, the case a = b = 0 is " +
                "excluded, so by the zero criterion N = 0 exactly when a = b and l is empty. The " +
                "divisor theorem gives: M(-1) divides a - b, b or a according as the pair of " +
                "values of l at -1 is (1, 1), (-1, 0) or (0, -1); and when M != 0, the leading " +
                "coefficient of M divides a - b, a common factor of the reverse of M at 2 and a + " +
                "b divides 2^(n+1) a, every word representing a vertex t != 1 has length at least " +
                "deg M, and, taking a = b = 1, every nonempty word representing the vertex 1 has " +
                "length at least deg M + 1. If moreover M != 0 and the vertex 1 is represented " +
                "by a nonempty word, the leading coefficient of M is a unit, by the remark on " +
                "the tail word in the divisor theorem with a = b = 1. When M = 0, N = 0, so a = b and l is empty: the only vertex of the form a " +
                "/ b is 1, and every word l with Q_l(lam) != 0 and Q_l(lam) = P_l(lam) is empty.")),
            Paragraph(Text(
                "Readings for rational constants (hand derivation). For lam in the rationals and " +
                "M = lam.den X - lam.num the leading coefficient is lam.den, M(-1) = -(lam.num + " +
                "lam.den), and the reverse of M at 2 is lam.den - 2 lam.num. With t = t.num / " +
                "t.den the three conclusions read: lam.den divides t.num - t.den, the " +
                "divisibility half of the frozen theorem edgeVertex_num_den of EdgeSubdivision " +
                "(its coprimality half follows from it and lowest terms); lam.num + lam.den divides t.num - " +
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
                "Literature. The statements are proved in this repository; the coefficient 1 at " +
                "X^n, the values at a root of x + 1 and the sum of the reflections at 2 have " +
                "published counterparts for Stern polynomials, recorded below and in their own " +
                "paragraphs. For " +
                "lam = 1 the two maps are those of the Calkin-Wilf tree. The parametrised " +
                "families of Calkin-Wilf trees were examined for the module EdgeBackward, with " +
                "the extent read for each work recorded in its Blueprint: Bates and Mansour, The " +
                "q-Calkin-Wilf tree, J. Combin. Theory Ser. A 118 (2011), abstract and snippets; " +
                "Mansour and Shattuck, Two further generalizations of the Calkin-Wilf tree, J. " +
                "Combinatorics 2 (2011) 507-524, the Introduction, Section 2 and the start of " +
                "Section 3; Han, Masuda, Singh and Thiel, The (u,v)-Calkin-Wilf forest, " +
                "arXiv:1411.1747, and Han et al., arXiv:1503.05263, read through a summary by a " +
                "fetch tool; Nathanson, arXiv:1406.2054, read through a summary with Theorem 1 " +
                "and Section 4 read verbatim; Nathanson, arXiv:1401.0012, and McConville, Propp " +
                "and Sagan, arXiv:2508.20026, abstracts only. The maps there are unimodular or, " +
                "for lam != 0 and lam != 1/2, conjugate to the two maps of this module by a " +
                "fractional linear transformation.")),
            Paragraph(Text(
                "For the statements of this module the following works on polynomial analogues of " +
                "the Stern sequence were read in addition. Mansour and Shattuck, Generalized " +
                "q-Calkin-Wilf trees and c-hyper m-expansions of integers, arXiv:1503.03949 " +
                "(2015): the full text was extracted, the Introduction, Section 2 and the start " +
                "of Section 3 were read verbatim and the remaining theorem statements were " +
                "scanned; it interprets the polynomials f_(m,c)(n; q) by hyper m-expansions, " +
                "labels m-ary trees by their ratios, and treats q = 1; the read part and a keyword " +
                "scan of the rest show no value at q = -1, no degree or leading-coefficient " +
                "statement and no divisibility statement. " +
                "Wakhare et al., Hyper b-ary expansions and Stern polynomials, arXiv:1810.11096 " +
                "(2018): read through a summary by a fetch tool; it gives product and matrix " +
                "representations and specialises only at z = 1, with no degree, " +
                "leading-coefficient or divisibility statement.")),
            Paragraph(Text(
                "Stern polynomials. The polynomials of this module are the Stern polynomials of " +
                "Klavzar, Milutinovic and Petr, Stern polynomials, Adv. in Appl. Math. 39 (2007) " +
                "86-95, doi:10.1016/j.aam.2006.01.003, defined by B_0 = 0, B_1 = 1, B_(2n) = t " +
                "B_n and B_(2n+1) = B_n + B_(n+1). Identification (hand derivation, not compiled; " +
                "checked by exact computation outside this repository on all 2047 words of " +
                "length at most 10): for a word l of length n, (reflect n P_l, reflect n Q_l) = " +
                "(B_a, B_b) with a and b odd and a + b = 2^(n+1), and every such pair occurs for " +
                "exactly one word. Proof: the empty word gives (B_1, B_1); reflecting the " +
                "recursion, a left step sends (P*, Q*) to (P*, t Q* + P*) and a right step to (Q* " +
                "+ t P*, Q*); the identity B_(2^m + k) = B_(2^m - k) + t B_k for 0 <= k <= 2^m " +
                "(induction on m, splitting k even and odd) turns these into (a, b) -> (a, a + " +
                "2b) and (a, b) -> (2a + b, b); the indices stay odd, their sum doubles, and the " +
                "two steps are the two halves a < b and a > b of the next level. Through it the " +
                "sum of the reflections at 2 is B_n(2) = n, stated in the introduction of that " +
                "paper and Theorem 5.1(3) of M. Ulas and O. Ulas, On certain arithmetic " +
                "properties of Stern polynomials, arXiv:1102.5109, together with a + b = " +
                "2^(n+1); the values at -1 correspond to Theorem 5.1(2) of Ulas and Ulas; and the " +
                "coefficient 1 at X^n reads as the constant term 1 of B_a for odd a (Ulas and " +
                "Ulas, Theorem 5.1(1)). Ulas and Ulas also prove Theorem 2.5, B_(k+1) B_(2^n - k) " +
                "- B_k B_(2^n - k - 1) = t^n, and Corollary 2.6(2), gcd(B_a, B_b) = 1 for odd a " +
                "and b with a + b = 2^n, which concern these pairs.")),
            Paragraph(Text(
                "Extent read. Klavzar, Milutinovic and Petr: the full text was extracted, the " +
                "abstract and introduction were read and the numbered statements were scanned; " +
                "the value B_n(2) = n is in its introduction. Ulas and Ulas: the abstract and the " +
                "statements of Theorems 2.3 and 2.5, Corollary 2.6 and Theorem 5.1 were read in " +
                "the text extracted from the arXiv PDF; the rest of the paper was not read, and " +
                "its journal publication data were not checked. Not found within this recorded " +
                "extent: the identification of the word pairs of the edge subdivision with these " +
                "Stern pairs, the bridge, the zero criterion and the divisor theorem, including " +
                "its reading at the leading coefficient. Not finding a statement does not show " +
                "that none exists; no novelty is claimed.")),
            Paragraph(Text(
                "Private lemmas: none. Classification of the statements: the bridge, the values " +
                "at a root of x + 1, the sum of the reflections at 2, the zero criterion and the " +
                "divisor theorem " +
                "carry new content; the swap symmetry is a helper consumed by the bridge, and the " +
                "degree bound is consumed by the sum of the reflections, the zero criterion and " +
                "the divisor theorem.")))));
}
