using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeConstantSieveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a field of characteristic zero, if 2 is a vertex of the edge subdivision with constant lam, then lam is a nonzero algebraic integer whose minimal polynomial M over the integers has M(-1) dividing 2 and whose reverse at 2 is coprime to num + den of every rational vertex; if moreover lam is a root of a nonzero integer polynomial of degree at most 2 and every positive integer is a vertex, then lam = 1, lam^2 + lam = 1 or lam^2 + 2 lam = 1.",
        H("A minimal-polynomial sieve for the constants of the edge subdivision"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) are " +
                "generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam, in a field with the convention x / 0 = 0. " +
                "For rational constants the frozen module EdgeSubdivision answers which " +
                "constants reach every positive rational slope: all_pos_edgeVertex_iff states, " +
                "for lam in the rationals, that every positive rational t is a vertex if and only " +
                "if lam = 1. Its two congruence sieves are edgeVertex_num_den (for rational lam " +
                "and a vertex t, t.den is coprime to lam.den and lam.den divides t.num - t.den) " +
                "and edgeVertex_num_add_den (for rational lam, a vertex t and an odd integer d " +
                "dividing 2 lam.num - lam.den, t.num + t.den is coprime to d). " +
                "The frozen module EdgeWordPair reads a vertex t as a ratio P_l(lam) / Q_l(lam) " +
                "of two integer polynomials of a word l, and its theorem dvd_of_dvd_edgePair " +
                "gives three divisibility facts for every divisor M of C a Q_l - C b P_l: at -1, " +
                "at the leading coefficient and at the reverse evaluated at 2. " +
                "This module is the consumer of that theorem at M = minpoly over the integers of " +
                "an algebraic constant lam, in every field of characteristic zero, and uses it " +
                "to bound the constants that reach every positive integer.")),
            Describe.Lean(
                DescribeId.Create("edge-constant-sieve"),
                DeclarationHandle.Create(Module + "isIntegral_of_edgeVertex_two"),
                H("The sieve when 2 is a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic zero and lam in F, and suppose that " +
                        "the slope 2 is a vertex for the constant lam. Then lam is integral over " +
                        "the integers and nonzero; writing M for the minimal polynomial of lam over " +
                        "the integers, the value M(-1) divides 2; and for every rational number q " +
                        "whose image in F is a vertex, the integer M.reverse(2) is coprime to " +
                        "q.num + q.den. The last clause covers every rational vertex, negative or " +
                        "zero ones included, and has the form of the frozen edgeVertex_num_add_den.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). At the constant 0 the left map is " +
                        "constantly 0 and the right map constantly 1, so the only vertices are 0 " +
                        "and 1; since 2 is neither in characteristic zero, lam != 0. " +
                        "A rational vertex q = a / b in lowest terms has, by " +
                        "edgeVertex_iff_exists_edgePair over the integers, a word l with " +
                        "q Q_l(lam) = P_l(lam); multiplying by b, the integer polynomial " +
                        "N = C a Q_l - C b P_l vanishes at lam. " +
                        "For q = 2 the polynomial C 2 Q_l - C 1 P_l has degree at most the length n " +
                        "of l and coefficient 2 - 1 = 1 at X^n (edgePair_natDegree_le_and_coeff), so " +
                        "it is monic and lam is integral. " +
                        "Since the integers are integrally closed, M divides every integer " +
                        "polynomial vanishing at lam (minpoly.isIntegrallyClosed_dvd of Mathlib), " +
                        "so M divides N and dvd_of_dvd_edgePair applies; M is monic, so its " +
                        "leading coefficient 1 is a non-zero-divisor. " +
                        "At q = 2 the three cases give M(-1) dividing 2 - 1, 1 or 2, hence 2. " +
                        "The reverse of M has constant coefficient equal to the leading coefficient " +
                        "1, so r = M.reverse(2) is odd. dvd_of_dvd_edgePair gives that r divides " +
                        "2^(n+1) a - (a + b) R for an integer R; a common divisor g of r and a + b " +
                        "then divides 2^(n+1) a, is coprime to the power of 2 because r is odd, so " +
                        "divides a and then b, and is a unit because a and b are coprime.")),
                    Paragraph(Text(
                        "Strength and necessity. " +
                        "The slope 2 cannot be replaced by 3 (hand derivation): over the rationals " +
                        "at lam = 1/2 the slope 3 = 1 + 1 / (1/2) is a vertex, while 1/2 is not " +
                        "integral over the integers. " +
                        "The point -1 of the divisibility cannot be replaced by 1 (compiled in the " +
                        "registration of this theorem): over the rationals at lam = 1 the slope " +
                        "2 = 1 + 1 / 1 is a vertex, while the minimal polynomial X - 1 vanishes at 1 " +
                        "and 0 does not divide 2. " +
                        "The choice of 2 (hand derivation from dvd_of_dvd_edgePair): for a slope " +
                        "a / b, M(-1) divides a - b, b or a and the leading coefficient divides " +
                        "a - b; at (a, b) = (2, 1) these are 1, 1 and 2, which makes the " +
                        "polynomial monic and bounds M(-1). " +
                        "The hypothesis CharZero F is needed for the statement to have its meaning: " +
                        "minpoly over the integers refers to the map from the integers to F, which " +
                        "is not injective in positive characteristic. " +
                        "Constants that are algebraic but not integral, for which 2 is not a " +
                        "vertex, are not treated here; a corresponding statement would use a " +
                        "primitive minimal polynomial and Gauss's lemma, and is not stated or " +
                        "proved in this repository.")),
                    Paragraph(Text(
                        "Registration. The registration reads the term M(-1) of the conclusion, M " +
                        "the minimal polynomial of lam over the integers, as the value of M at the " +
                        "integer -1, with the field and lam as parameters. The rejected reading " +
                        "evaluates at -1 + 2 = 1 and fails over the rationals at lam = 1, by the example above " +
                        "(compiled in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-constant-sieve-quadratic"),
                DeclarationHandle.Create(Module + "eq_of_forall_natCast_edgeVertex"),
                H("Constants of degree at most two that reach every positive integer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field of characteristic zero and lam in F a root of a nonzero " +
                        "integer polynomial of degree at most 2. If every positive integer is a " +
                        "vertex for the constant lam, then lam = 1, lam^2 + lam = 1 or " +
                        "lam^2 + 2 lam = 1.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The sieve applies with the slope 2: lam " +
                        "is a nonzero algebraic integer and M(-1) divides 2. M divides the given " +
                        "polynomial, so M has degree 1 or 2. For every positive integer k the " +
                        "sieve at the vertex k makes r = M.reverse(2) coprime to k + 1; r is odd, " +
                        "hence nonzero, and if |r| >= 2 the choice k = |r| - 1 makes r coprime to " +
                        "|r|, which is impossible, so r = 1 or r = -1. " +
                        "The values of M at -1, of its reverse at 2, and of M at lam are expanded " +
                        "in its three lowest coefficients. " +
                        "In degree one M = X + c and r = 1 + 2 c, so c = 0 or c = -1; c = 0 would " +
                        "give lam = 0, so lam = 1. " +
                        "In degree two M = X^2 + b X + c. If c = 0 then lam (lam + b) = 0, so " +
                        "lam = -b and M would divide X + b, of degree 1; hence c != 0. Then " +
                        "r = 1 + 2 b + 4 c is 1 or -1 and M(-1) = 1 - b + c is one of 1, -1, 2, -2; " +
                        "with c != 0 the integer solutions are (b, c) = (2, -1) and (1, -1), that " +
                        "is lam^2 + 2 lam = 1 and lam^2 + lam = 1.")),
                    Paragraph(Text(
                        "Strength and necessity. " +
                        "Only positive integers are required to be vertices, which is weaker than " +
                        "the hypothesis of all_pos_edgeVertex_iff; the proof uses the slope 2 and " +
                        "one further slope depending on lam. " +
                        "The hypothesis cannot be reduced to the slope 2 alone (compiled in the " +
                        "registration of this theorem): over the reals at the golden ratio lam, " +
                        "with lam^2 = lam + 1, a root of X^2 - X - 1, the slope " +
                        "2 = 1 + (1 + 1 / lam) / lam is a vertex, while lam satisfies none of the " +
                        "three equations. Whether a finite set of slopes independent of lam " +
                        "suffices is not known. " +
                        "Each case of the conclusion occurs or is open: " +
                        "lam = 1 occurs, since over the rationals every positive rational is a " +
                        "vertex at the constant 1 (frozen theorem edgeVertex_one_iff) and lam is a " +
                        "root of X - 1 (hand derivation from that theorem). " +
                        "lam^2 + lam = 1 occurs at both roots by the result of the module " +
                        "EdgeGolden, which is not among the imports of this module: there a slope " +
                        "a + b lam is a vertex exactly when a + b lam0 is positive for the positive " +
                        "root lam0 of the same polynomial in an ordered field, and the positive " +
                        "integers have (a, b) = (n, 0). " +
                        "lam^2 + 2 lam = 1 is open: an exact computation outside the repository " +
                        "(rational coordinates in the quadratic field, no floating point) found the " +
                        "integers 1 to 3000 to be vertices at sqrt 2 - 1, and no proof is known. " +
                        "The degree bound is kept because the first theorem does not exclude " +
                        "higher degrees: for example X^3 + X^2 + X - 1, irreducible over the " +
                        "rationals since it has no root among 1 and -1, has M(-1) = -2 and reverse " +
                        "-X^3 + X^2 + X + 1 with value -1 at 2 (hand computation), so its roots " +
                        "pass both conditions; whether they reach every positive integer is not " +
                        "known. " +
                        "Characteristic zero is needed: in the field with 7 elements, lam = 5 is a " +
                        "root of X - 5 and all seven elements are vertices under the convention " +
                        "x / 0 = 0 (1 -> 2 and 4 by one step, 4 -> 0 since 1 + 5 * 4 = 0, " +
                        "4 -> 6, 6 -> 3 and 5), while 5 != 1, 5^2 + 5 = 2 and 5^2 + 2 * 5 = 0 " +
                        "(compiled against this module outside the repository, by an explicit " +
                        "chain of steps and decide on the equalities in the field with 7 " +
                        "elements).")),
                    Paragraph(Text(
                        "Registration. The registration reads the slope (n : F) of the hypothesis " +
                        "on all positive integers as the cast of the natural number n, with the " +
                        "field as parameter. The rejected reading replaces it by the slope 2 for " +
                        "every n and fails over the reals at the golden ratio, by the example above " +
                        "(compiled in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Relation to the frozen modules. dvd_of_dvd_edgePair of EdgeWordPair is the source " +
                "of the three divisibility facts, and this module is its consumer, together with " +
                "edgeVertex_iff_exists_edgePair and edgePair_natDegree_le_and_coeff. The rational " +
                "results of EdgeSubdivision (all_pos_edgeVertex_iff, edgeVertex_num_den, " +
                "edgeVertex_num_add_den) treat rational constants through their numerator and " +
                "denominator; this module treats algebraic integer constants through their minimal " +
                "polynomial over the integers. At the non-integral rational constant 1/2 the " +
                "corresponding fact, that t.num + t.den is a power of 2, follows from the frozen " +
                "edgeVertex_num_add_den and is not restated here.")),
            Paragraph(Text(
                "Literature. Stance: repo-derived; no novelty is claimed. Both statements are " +
                "derived here from the frozen theorems of EdgeWordPair and EdgeSubdivision with " +
                "standard facts on minimal polynomials. A literature check by web search found " +
                "neither statement in the scope read, and not finding a statement in this scope " +
                "does not show that none exists. Extent read for each work, as recorded by that " +
                "check: " +
                "Langeveld and Ralston, On a tree of rational functions related to continued " +
                "fractions, arXiv:2512.11595: abstract page and the HTML version through targeted " +
                "questions to a page-reading tool, not line by line. It is the closest in form: " +
                "for a tree with inverse branches x / (x + t) and x t / (x + t), evaluation is a " +
                "bijection onto the rationals in (0, 1) if and only if x is a positive integer " +
                "(Theorem 1.1(2), Proposition 2.4, for rational x), and the irrational and " +
                "algebraic case is stated there as non-trivial and left open. It is a different " +
                "family (its branch x t / (x + t) has multiplier 1 at its fixed point 0 for every " +
                "x, while the left map here has multiplier lam at 0, equal to 1 only for " +
                "lam = 1), with a different target set, so it neither implies nor contradicts " +
                "this module (inference, no conjugacy check beyond the multiplier). " +
                "Morier-Genoud, Ovsienko and Veselov, Burau representation of braid groups and " +
                "q-rationals, arXiv:2309.04240: numbered statements extracted by a page-reading " +
                "tool, not line by line; special points of q-rationals are algebraic integers, " +
                "the nearest result to the integrality part of the first theorem, but they are " +
                "poles, not solutions of value = 2. " +
                "Mansour and Shattuck, Generalized q-Calkin-Wilf trees and c-hyper m-expansions " +
                "of integers, arXiv:1503.03949: abstract and Section 1 in full and a keyword " +
                "search; a different polynomial family, with the only numerical specialisation " +
                "q = 1. " +
                "Miller et al., Combinatorial and Additive Number Theory Problem Sessions, " +
                "arXiv:1406.3558: keyword search and the two hits in full; open questions on " +
                "other trees reaching every positive rational, with integer matrices and a " +
                "varying root, not a varying multiplier. " +
                "Javaheri, Dynamics of semigroup actions of linear fractional transformations, " +
                "and Scherich, Classification of the discrete real specializations of the Burau " +
                "representation of B_3, arXiv:1801.08203: abstracts only. " +
                "Works covered by the literature checks of the sibling modules (Degli " +
                "Esposti, Isola and Knauf; Ulas and Ulas; Ulas; Gawron; Schinzel; Altizio, " +
                "arXiv:2511.03847; Stanley and Wilf; Dilcher and Ericksen; Wakhare et al.; " +
                "Bapat, Becker and Licata) were not re-read for this module; according to those " +
                "checks none states these results. Several further works were seen only " +
                "through search-engine summaries and were not opened, among them Schinzel, On " +
                "the factors of Stern polynomials II, and Altizio's thesis. The tree itself is " +
                "attested in the literature; no statement on sqrt 2 - 1 as a constant was found " +
                "in the scope read.")),
            Paragraph(Text(
                "Classification. Both theorems carry new content: the integrality from the " +
                "monic polynomial C 2 Q_l - C 1 P_l, the coprimality argument from the odd value " +
                "of the reverse, the unit value of the reverse and the integer solution in two " +
                "degrees are not instances of the frozen theorems. utility: none, because both " +
                "are general theorems over every field of characteristic zero and no declaration " +
                "is a finite computation, a checker, a numerical reduction or a certified " +
                "instance.")),
            Paragraph(Text(
                "Private lemmas and their consumers. The lemma that the vertices at the constant 0 " +
                "are 0 and 1 in every field is a separate declaration because the frozen lemma " +
                "of EdgeSubdivision is private and stated over the rationals only, and the frozen " +
                "lemma of EdgeHalf is private and concerns the constant 2^(-1) in characteristic " +
                "two; no public statement gives it. It is consumed by the sieve theorem. The " +
                "lemma producing, for a rational vertex, an integer polynomial vanishing at lam, " +
                "the lemma that an integer polynomial with odd constant coefficient has an odd " +
                "value at 2, and the coprimality lemma for an odd divisor of " +
                "2^k a - (a + b) R are consumed by the sieve theorem; the parity lemma is also " +
                "consumed by the classification theorem.")))));
}
