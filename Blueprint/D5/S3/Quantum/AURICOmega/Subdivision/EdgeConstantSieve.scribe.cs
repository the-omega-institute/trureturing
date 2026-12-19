using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeConstantSieveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every field the vertices of the edge subdivision at the constant 0 are exactly 0 and 1; over a commutative ring R, a vertex t with b t = a makes (a - b) lam integral over R; over an integrally closed domain R with lam integral and minimal polynomial M, a vertex t with b t = a for coprime a, b has M(-1) dividing a - b, b or a and M.reverse(2) coprime to a + b; in characteristic zero, if 2 is a vertex and every odd prime divides num + den of some rational vertex, then lam is nonzero, M(-1) divides 2 and M.reverse(2) is 1 or -1 for M over the integers, and if moreover lam is a root of a nonzero integer polynomial of degree at most 2, then lam = 1, lam^2 + lam = 1 or lam^2 + 2 lam = 1.",
        H("A minimal-polynomial sieve for the constants of the edge subdivision"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (the definition EdgeVertex of " +
                "the module EdgeSubdivision) are generated from the slope 1 by the left map " +
                "L(t) = lam t / (1 + lam t) and the right map R(t) = 1 + t / lam, in a field with " +
                "the convention x / 0 = 0. For rational constants the frozen theorem " +
                "all_pos_edgeVertex_iff of EdgeSubdivision states that every positive rational t " +
                "is a vertex if and only if lam = 1, and its two congruence sieves are " +
                "edgeVertex_num_den (for rational lam and a vertex t, t.den is coprime to lam.den " +
                "and lam.den divides t.num - t.den) and edgeVertex_num_add_den (for rational lam, " +
                "a vertex t and an odd integer d dividing 2 lam.num - lam.den, t.num + t.den is " +
                "coprime to d). For the constants with lam^2 + lam = 1 in a field of characteristic " +
                "zero, the frozen theorem edgeVertex_golden of EdgeGolden states that every vertex " +
                "is a + b lam with rational a and b, and that a + b lam is a vertex exactly when " +
                "a + b lam0 > 0, for the positive root lam0 of the same equation in an ordered " +
                "field. The frozen module EdgeWordPair reads a vertex as a ratio of two " +
                "polynomials of a word: by edgeVertex_iff_exists_edgePair, for coefficients in any " +
                "commutative semiring R, t is a vertex exactly when some word l has Q_l(lam) != 0 " +
                "and t Q_l(lam) = P_l(lam). Its theorem dvd_of_dvd_edgePair states, over a " +
                "commutative ring A, for every divisor M of N = C a Q_l - C b P_l with l of " +
                "length n: M(-1) divides a - b, b or a, according to the values of P_l and Q_l " +
                "at -1; and, when the leading coefficient of M is a non-zero-divisor of A, that " +
                "leading coefficient divides a - b, the degree of M is at most n when N != 0 (less " +
                "than n when moreover a = b), and M.reverse(2) divides " +
                "2^(n+1) a - (a + b) (reflect n P_l)(2). " +
                "This module reads these facts at the minimal polynomial M of lam over a ring R. " +
                "Its results are necessary conditions on the constant, and a classification of " +
                "the constants of degree at most 2 that satisfy them.")),
            Describe.Lean(
                DescribeId.Create("edge-constant-zero"),
                DeclarationHandle.Create(Module + "edgeVertex_zero_iff"),
                H("The constant 0"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In every field F, a slope t is a vertex for the constant 0 if and only " +
                        "if t = 0 or t = 1.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). At the constant 0 the left map is " +
                        "0 t / (1 + 0 t) = 0 and the right map is 1 + t / 0 = 1, so induction on " +
                        "EdgeVertex gives t = 0 or t = 1. Conversely 1 is the root and 0 = L(1).")),
                    Paragraph(Text(
                        "Strength and necessity. The statement is an equivalence in every field " +
                        "and has no hypothesis. It is consumed by the fourth theorem, where it " +
                        "gives lam != 0.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 0 of the statement as " +
                        "the zero of a zero structure: the parameter is the field F with its " +
                        "field structure, the state is a zero structure on F (in the statement, " +
                        "the one the field structure induces), and the observation is its zero. " +
                        "The rejected reading takes the one of the field and fails over the " +
                        "rationals at t = 2: at the constant 1 the slope 2 = 1 + 1 / 1 is a " +
                        "vertex, while 2 is neither 0 nor 1 (compiled in the registration of this " +
                        "theorem). The observation depends on the state: on the rationals, the " +
                        "zero structures with zero 0 and with zero 1 give 0 and 1 (compiled in " +
                        "the registration)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-constant-integral"),
                DeclarationHandle.Create(Module + "isIntegral_sub_smul_of_edgeVertex"),
                H("Integrality from a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let R be a commutative ring with an algebra map to a field F, and lam, t " +
                        "in F. If t is a vertex for the constant lam and b t = a for a, b in R, " +
                        "then (a - b) lam is integral over R.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Take a word l for t from " +
                        "edgeVertex_iff_exists_edgePair. With b t = a, the polynomial " +
                        "N = C a Q_l - C b P_l vanishes at lam. By " +
                        "edgePair_natDegree_le_and_coeff, N has degree at most the length n of l " +
                        "and coefficient a - b at X^n. If a - b = 0 the conclusion is that 0 is " +
                        "integral. Otherwise a - b is the leading coefficient of N, and " +
                        "isIntegral_leadingCoeff_smul of Mathlib gives the conclusion.")),
                    Paragraph(Text(
                        "Strength and necessity. R is any commutative ring and F has no " +
                        "characteristic hypothesis. The coefficient a - b cannot be removed " +
                        "(checked in Lean outside the repository): over the rationals at " +
                        "lam = 1/2 the slope 3 = R(1) is a vertex (the frozen edgeVertex_half_iff " +
                        "of EdgeHalf also gives this), and with (a, b) = (3, 1) the element " +
                        "2 (1/2) = 1 is integral, while 1/2 is not integral over the integers. " +
                        "Readings (hand derivation): for a rational vertex q in a field of " +
                        "characteristic zero, R = Z and (a, b) = (q.num, q.den) give that " +
                        "(q.num - q.den) lam is integral; at the vertex 2 with (a, b) = (2, 1), " +
                        "lam itself is integral, which is the step used in the proof of the fourth " +
                        "theorem (compiled in this module).")),
                    Paragraph(Text(
                        "Registration. The registration reads the coefficient a - b of the " +
                        "conclusion: the parameters are the commutative ring R and the element a, " +
                        "the state is the element b, and the observation is a - b. The rejected " +
                        "reading a + b fails for the integers in the rationals (both lifted to the " +
                        "universe of the statement) at lam = 1/3, t = 1 and (a, b) = (1, 1): the " +
                        "coefficient becomes 2 and 2/3 is not integral over the integers (compiled " +
                        "in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-constant-sieve"),
                DeclarationHandle.Create(Module + "sieve_of_isIntegral"),
                H("The sieve for an integral constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let R be an integrally closed domain, F a field that is a torsion-free " +
                        "R-algebra, and lam in F integral over R with minimal polynomial M. If t " +
                        "is a vertex for the constant lam and b t = a for coprime a, b in R, then " +
                        "M(-1) divides a - b, b or a, and the value M.reverse(2) of the reverse of " +
                        "M at 2 is coprime to a + b.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). As in the second theorem, " +
                        "N = C a Q_l - C b P_l vanishes at lam. Since R is integrally closed and F " +
                        "is torsion-free over R, M divides N (minpoly.isIntegrallyClosed_dvd of " +
                        "Mathlib), so dvd_of_dvd_edgePair applies; M is monic, so its leading " +
                        "coefficient 1 is a non-zero-divisor. This gives the three cases for M(-1) " +
                        "and that r = M.reverse(2) divides 2^(n+1) a - (a + b) X2 with " +
                        "X2 = (reflect n P_l)(2). The reverse of M has constant coefficient 1, so " +
                        "2 divides r - 1, r is coprime to 2 and to 2^(n+1): u r + v 2^(n+1) = 1. " +
                        "Writing r k = 2^(n+1) a - (a + b) X2 and x a + y b = 1, the identity " +
                        "(x - y)(a u + v k) r + (x v X2 + y (1 - v X2)) (a + b) = 1 shows that r is " +
                        "coprime to a + b.")),
                    Paragraph(Text(
                        "Strength and necessity. " +
                        "The hypothesis that lam is integral cannot be removed (checked in Lean " +
                        "outside the repository): over the integers and the rationals at " +
                        "lam = 1/2, t = 1 and (a, b) = (1, 1), the minimal polynomial of 1/2 is 0 " +
                        "by the convention of Mathlib for non-integral elements, its reverse is 0 " +
                        "at 2, and 0 is not coprime to 2. " +
                        "Coprimality of a and b cannot be removed (checked in Lean outside the " +
                        "repository): at lam = 2, t = 1 and (a, b) = (3, 3), the minimal " +
                        "polynomial is X - 2, its reverse 1 - 2 X is -3 at 2, and -3 is not " +
                        "coprime to 6. " +
                        "The hypotheses that R is integrally closed and that F is torsion-free " +
                        "over R are those of minpoly.isIntegrallyClosed_dvd, which the proof uses. " +
                        "Without them the minimal polynomial is in general one choice among " +
                        "several monic polynomials of least degree vanishing at lam (hand " +
                        "derivation: for R = Z[sqrt -3] and lam = (-1 + sqrt -3)/2, adding to " +
                        "X^2 + X + 1 any multiple of 2 X + 1 - sqrt -3 gives another one; in a " +
                        "field of positive characteristic p with R = Z there are infinitely many, " +
                        "differing by multiples of p), and the statement then depends on the choice " +
                        "made by the definition. Whether these two hypotheses can be removed is not " +
                        "known. " +
                        "Consequences over the rationals (hand derivation): for an integer " +
                        "constant k the minimal polynomial is X - k and r = 1 - 2 k, so the " +
                        "coprimality is the frozen edgeVertex_num_add_den with d = 2 k - 1; and " +
                        "at the vertex 2, the second theorem with (a, b) = (2, 1) " +
                        "makes lam an integer k != 0 (first theorem), and -1 - k divides 2, so 2 " +
                        "is a vertex exactly at lam = 1, -2 and -3 (where 2 = R(1), L(1) and " +
                        "L(R(1)) respectively).")),
                    Paragraph(Text(
                        "Registration. The registration reads the evaluation at the point 2 of the " +
                        "reverse of M: the parameter is the commutative ring R, the state is a " +
                        "polynomial over R, and the observation is its value at 2. The rejected " +
                        "reading evaluates at 3 and fails for the lifted integers in the lifted " +
                        "rationals at lam = t = 1 and (a, b) = (1, 1): the minimal polynomial of 1 " +
                        "is X - 1, its reverse 1 - X is -2 at 3, and -2 is not coprime to 2 " +
                        "(compiled in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-constant-residues"),
                DeclarationHandle.Create(Module + "minpoly_of_edgeVertex_two_of_residues"),
                H("The slope 2 and the odd primes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic zero and lam in F. Suppose that the " +
                        "slope 2 is a vertex for the constant lam (h2), and that every odd prime p " +
                        "divides q.num + q.den for some rational number q whose image in F is a " +
                        "vertex (hres). Then lam != 0, the minimal polynomial M of lam over the " +
                        "integers has M(-1) dividing 2, and M.reverse(2) is 1 or -1.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The first theorem and h2 give lam != 0. " +
                        "The second theorem at the vertex 2 with (a, b) = (2, 1) makes lam " +
                        "integral over the integers, and the third theorem at (2, 1) gives that " +
                        "M(-1) divides 1, 1 or 2, hence 2. The third theorem at the root 1 with " +
                        "(a, b) = (1, 1) makes r = M.reverse(2) coprime to 2. If r were not 1 or " +
                        "-1, a prime factor p of r would be odd, and the rational vertex q given " +
                        "by hres would have p dividing both r and q.num + q.den, against the " +
                        "third theorem at (a, b) = (q.num, q.den).")),
                    Paragraph(Text(
                        "Strength and necessity. " +
                        "hres cannot be removed: over the rationals at lam = -3 the slope " +
                        "2 = L(R(1)) is a vertex, the minimal polynomial is X + 3, and its reverse " +
                        "1 + 3 X is 7 at 2 (compiled in the registration of this theorem); hres " +
                        "fails there at p = 7, because 7 divides 2 (-3) - 1 and the frozen " +
                        "edgeVertex_num_add_den makes num + den of every rational vertex coprime " +
                        "to 7 (hand derivation). At the golden ratio, a root of X^2 - X - 1, the " +
                        "slope 2 = R(R(1)) is a vertex (checked in Lean outside the repository), " +
                        "and the reverse of X^2 - X - 1 is -5 at 2 (checked in Lean outside the " +
                        "repository; that X^2 - X - 1 is the minimal polynomial is a hand " +
                        "derivation). " +
                        "CharZero F cannot be removed (checked in Lean outside the repository): in " +
                        "the field with 2 elements at lam = 0 the slope 2 = 0 is a vertex and " +
                        "every element is a vertex, so h2 and hres hold (q = p - 1), while " +
                        "lam != 0 fails; in the field with 7 elements at lam = 5 all seven " +
                        "elements are vertices (1 -> 2 and 4 by one step, 4 -> 0 since " +
                        "1 + 5 * 4 = 0, 4 -> 6, 6 -> 3 and 5), so h2 and hres hold, while the " +
                        "minimal polynomial of 5 over the integers is X + c with c congruent to 2 " +
                        "modulo 7, and " +
                        "M(-1) = c - 1 dividing 2 forces c = 2 and then r = 1 + 2 c = 5. " +
                        "h2 cannot be removed (checked in Lean outside the repository): over the " +
                        "rationals at lam = -1/2 the slope -1 = R(1) is a vertex with " +
                        "num + den = 0, so hres holds for every prime; 2 is not a vertex, by the " +
                        "frozen edgeVertex_num_den (lam.den = 2 does not divide 2 - 1); and -1/2 is " +
                        "not integral, so its minimal polynomial is 0 and M(-1) = 0 does not " +
                        "divide 2. In the proof h2 gives the integrality and M(-1) | 2. The " +
                        "conclusion lam != 0 also follows from hres alone (checked in Lean outside " +
                        "the repository): at the constant 0 the only vertices are 0 and 1 (first " +
                        "theorem), with num + den equal to 1 and 2, and neither is divisible by 3. " +
                        "hres is required only for odd primes because r is always odd (compiled " +
                        "in this module, in the proof of the third theorem), and its instance " +
                        "p = 3 follows from h2 with q = 2 and num + den = 3 (hand derivation). " +
                        "The parts of the conclusion: the integrality of lam is not stated " +
                        "because M(-1) | 2 implies it, since the minimal polynomial of a " +
                        "non-integral element is 0 and 0 does not divide 2 (compiled in this " +
                        "module, in the proof of the fifth theorem). lam != 0 does not follow from " +
                        "the other two parts (checked in Lean outside the repository): at lam = 0 " +
                        "over the rationals the minimal polynomial is X, M(-1) = -1 divides 2, and " +
                        "r = 1. From h2 alone the divisibility M(-1) | 2 is exact: each of the " +
                        "values -2, -1, 1 and 2 occurs at a constant where 2 is a vertex, for " +
                        "example at the roots of X - 1, X^2 - 2, X^2 - X - 1 and X + 3 (exact " +
                        "computation outside the repository; for X + 3 the vertex 2 and the " +
                        "minimal polynomial are compiled in the registration of this theorem). " +
                        "Under both hypotheses the values -2 (lam = 1) and -1 (lam^2 + lam = 1) " +
                        "occur (hand derivation from the examples of the fifth theorem); whether " +
                        "1 or 2 occurs is not known. Whether every constant satisfying the " +
                        "conclusion satisfies the hypotheses is not known: X^3 + 3 X^2 - 1 " +
                        "satisfies the conclusion (M(-1) = 1, r = -1), and 18 is not a vertex " +
                        "there (exact computation outside the repository). " +
                        "For constants of degree above 2 this theorem is the only statement of the " +
                        "module: for example X^3 + X^2 + X - 1 (M(-1) = -2, r = -1) satisfies the " +
                        "conclusion, and the integers 2 to 2000 are vertices there (exact " +
                        "computation outside the repository).")),
                    Paragraph(Text(
                        "Registration. The registration reads the divisor (p : Z) of hres as the " +
                        "cast of the natural number p; there are no parameters and the state is " +
                        "p. The rejected reading replaces the divisor by 1, which makes hres hold " +
                        "at every constant with q = 1, and fails over the rationals at lam = -3 by " +
                        "the example above (compiled in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-constant-quadratic"),
                DeclarationHandle.Create(Module + "eq_of_edgeVertex_two_of_residues"),
                H("Constants of degree at most two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic zero and lam in F a root of a nonzero " +
                        "integer polynomial of degree at most 2. If the slope 2 is a vertex and " +
                        "every odd prime p divides q.num + q.den for some rational vertex q, then " +
                        "lam = 1, lam^2 + lam = 1 or lam^2 + 2 lam = 1.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The fourth theorem gives lam != 0, " +
                        "M(-1) | 2 and r = M.reverse(2) = 1 or -1 for the minimal polynomial M " +
                        "over the integers. M(-1) | 2 excludes M = 0, so lam is integral, M divides " +
                        "the given polynomial and has degree 1 or 2. The values of M at -1, of its " +
                        "reverse at 2 and of M at lam are expanded in its three lowest " +
                        "coefficients. In degree one M = X + c and r = 1 + 2 c, so c = 0 or " +
                        "c = -1; c = 0 would give lam = 0, so lam = 1. In degree two " +
                        "M = X^2 + b X + c. If c = 0 then lam (lam + b) = 0, so lam = -b and M " +
                        "would divide X + b, of degree 1; hence c != 0. Then r = 1 + 2 b + 4 c is " +
                        "1 or -1 and M(-1) = 1 - b + c is one of 1, -1, 2, -2; with c != 0 the " +
                        "integer solutions are (b, c) = (2, -1) and (1, -1), that is " +
                        "lam^2 + 2 lam = 1 and lam^2 + lam = 1.")),
                    Paragraph(Text(
                        "Strength and necessity. " +
                        "hres, CharZero F and h2 cannot be removed, by the examples of the fourth " +
                        "theorem: lam = -3 is a root of X + 3 and satisfies none of the three " +
                        "equations (compiled in the registration of this theorem); the golden " +
                        "ratio satisfies none of them (checked in Lean outside the repository); " +
                        "in the field with 2 elements lam = 0 is a root of X, and in the field " +
                        "with 7 elements lam = 5 is a root of X - 5, with 5 != 1, 5^2 + 5 = 2 " +
                        "and 5^2 + 2 * 5 = 0 there (checked in Lean outside the repository); and " +
                        "lam = -1/2 is a root of 2 X + 1 and satisfies none of the three " +
                        "equations (checked in Lean outside the repository). " +
                        "Each case of the conclusion occurs or is open. lam = 1 occurs: in every " +
                        "field R(n) = n + 1 at the constant 1, so every positive integer is a " +
                        "vertex (checked in Lean outside the repository), h2 holds and hres holds " +
                        "with q = p - 1; over the rationals this is also part of the frozen " +
                        "edgeVertex_one_iff of EdgeSubdivision. lam^2 + lam = 1 occurs at both " +
                        "roots: the frozen edgeVertex_golden, with lam0 the positive root in the " +
                        "reals, makes every positive integer n = n + 0 lam a vertex (hand " +
                        "derivation). lam^2 + 2 lam = 1 is open: at sqrt 2 - 1 the integers 1 to " +
                        "3000 are vertices, each reached in at most 160 steps (exact computation " +
                        "outside the repository, with rational coordinates in the quadratic " +
                        "field), so h2 holds and hres holds for the odd primes up to 3001 with " +
                        "q = p - 1; whether hres holds for every odd prime is not known. " +
                        "The degree bound: the monic cubics X^3 + u X^2 + v X + c with M(-1) in " +
                        "{1, -1, 2, -2} and r = 1 or -1 form four one-parameter families in c " +
                        "(hand derivation: for each c the two linear conditions on (u, v) have " +
                        "four integer solutions). At X^3 + X^2 + X - 1 and X^3 + 2 X^2 + X - 1 the " +
                        "integers 2 to 2000 are vertices, at X^3 + 3 X^2 - 1 the integer 18 is " +
                        "not, and the other candidates with |c| <= 4 fail at 2 or 4 (exact " +
                        "computation outside the repository). The classification is therefore " +
                        "stated for degree at most 2 only. " +
                        "Constants that are algebraic but not integral are not treated: a " +
                        "corresponding statement would use a primitive minimal polynomial and " +
                        "Gauss's lemma, and is not stated or proved in this repository.")),
                    Paragraph(Text(
                        "Registration. The registration reads the divisor (p : Z) of hres as in the " +
                        "fourth theorem. The rejected reading, the divisor 1, fails over the " +
                        "rationals at lam = -3, a root of X + 3, by the example above (compiled in " +
                        "the registration of this theorem)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Relation to the frozen modules. From EdgeWordPair the module uses " +
                "edgeVertex_iff_exists_edgePair, edgePair_natDegree_le_and_coeff and " +
                "dvd_of_dvd_edgePair, of which it is the first consumer. From EdgeSubdivision it " +
                "uses only the definition EdgeVertex; the theorems all_pos_edgeVertex_iff, " +
                "edgeVertex_one_iff, edgeVertex_num_den and edgeVertex_num_add_den of that module, " +
                "edgeVertex_half_iff of EdgeHalf and edgeVertex_golden of EdgeGolden are cited " +
                "above for comparison and in the examples, and are not used in the proofs. The " +
                "rational results of EdgeSubdivision treat rational constants through their " +
                "numerator and denominator; this module treats integral constants through their " +
                "minimal polynomial. At the non-integral rational constant 1/2 the corresponding " +
                "fact, that t.num + t.den is a power of 2 for every positive vertex t, follows " +
                "from edgeVertex_num_add_den because every odd d divides 2 * 1 - 2 = 0 (hand " +
                "derivation). The first theorem is the two-sided form, in every field, of the " +
                "private lemma edgeVertex_zero of EdgeSubdivision (over the rationals, one " +
                "direction) and of the private lemma eq_zero_or_one_of_two_eq_zero of EdgeHalf " +
                "(at the constant 2^(-1) when 2 = 0); those frozen modules are not changed here.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived; no novelty is claimed. The five statements are " +
                "derived here from the frozen theorems of EdgeWordPair, the definition EdgeVertex " +
                "of EdgeSubdivision and standard facts on minimal polynomials. A literature check " +
                "by web search found none of the statements in the scope read, and not finding a " +
                "statement in this scope does not show that none exists. Extent read for each " +
                "work, as recorded by that check: " +
                "Langeveld and Ralston, On a tree of rational functions related to continued " +
                "fractions, arXiv:2512.11595: abstract page and the HTML version through targeted " +
                "questions to a page-reading tool, not line by line. It is the closest in form to " +
                "the fifth theorem: for a tree with inverse branches x / (x + t) and " +
                "x t / (x + t), evaluation is a bijection onto the rationals in (0, 1) if and " +
                "only if x is a positive integer (Theorem 1.1(2), Proposition 2.4, for rational " +
                "x), and the irrational and algebraic case is stated there as non-trivial and " +
                "left open. It is a different family (its branch x t / (x + t) has multiplier 1 " +
                "at its fixed point 0 for every x, while the left map here has multiplier lam at " +
                "0, equal to 1 only for lam = 1), with a different target set, so it neither " +
                "implies nor contradicts this module (inference, no conjugacy check beyond the " +
                "multiplier). " +
                "Morier-Genoud, Ovsienko and Veselov, Burau representation of braid groups and " +
                "q-rationals, arXiv:2309.04240: numbered statements extracted by a page-reading " +
                "tool, not line by line; special points of q-rationals are algebraic integers, " +
                "the nearest result to the integrality statement of the second theorem " +
                "(inference), but they are poles, not solutions of an equation value = t, and " +
                "nothing is said there on which values are attained at a fixed q. " +
                "Mansour and Shattuck, Generalized q-Calkin-Wilf trees and c-hyper m-expansions " +
                "of integers, arXiv:1503.03949: abstract and Section 1 in full and a keyword " +
                "search; a different polynomial family, with the only numerical specialisation " +
                "q = 1. " +
                "Steven J. Miller, Combinatorial and Additive Number Theory Problem Sessions, " +
                "arXiv:1406.3558, a collection of problems posed by several participants: " +
                "keyword search and the two hits in full; open questions on other trees reaching " +
                "every positive rational, with integer matrices and a varying root, not a " +
                "varying multiplier. " +
                "Javaheri, Dynamics of semigroup actions of linear fractional transformations, " +
                "Dyn. Syst. 29 (2014), and Scherich, Classification of the discrete real " +
                "specializations of the Burau representation of B_3, arXiv:1801.08203: abstracts " +
                "only. " +
                "Works read for neighbouring statements in the literature checks of the sibling " +
                "modules (Degli Esposti, Isola and Knauf; Ulas and Ulas; Ulas; Gawron; Schinzel; " +
                "Altizio, arXiv:2511.03847; Stanley and Wilf; Dilcher and Ericksen; Wakhare et " +
                "al.; the lecture notes of Morier-Genoud and Ovsienko; Bapat, Becker and Licata) " +
                "were not re-read for this module; according to those checks none states these " +
                "results. Several further works were seen only through search-engine summaries " +
                "and were not opened, among them Schinzel, On the factors of Stern polynomials " +
                "II; Dilcher, Kidwai and Tomkins; Rosen and Schmidt (1992); Bates and Mansour; " +
                "and Altizio's thesis On Stern polynomials and their zeroes. The tree itself is " +
                "attested in the literature; no statement on sqrt 2 - 1 as a constant was found " +
                "in the scope read.")),
            Paragraph(Text(
                "Classification. Each theorem carries new content: the induction at the constant " +
                "0; the leading coefficient a - b of C a Q_l - C b P_l, which connects the vertex " +
                "to isIntegral_leadingCoeff_smul; the coprimality of the reverse value with " +
                "a + b, obtained from its odd value and an explicit linear combination over any " +
                "integrally closed domain; the values 1 and -1 of the reverse, obtained from an " +
                "odd prime factor and hres; and the integer solutions in degrees 1 and 2. None " +
                "of these is an instance of a frozen theorem. utility: none, because all five " +
                "are general theorems and no declaration is a finite computation, a checker, a " +
                "numerical reduction or a certified instance.")),
            Paragraph(Text(
                "Private lemmas. The module has no private declarations; each theorem consumes " +
                "only frozen declarations, Mathlib and the theorems above it.")))));
}
