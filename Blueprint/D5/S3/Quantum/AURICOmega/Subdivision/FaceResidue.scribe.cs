using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class FaceResidueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/FaceResidue.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real face multiplier theta and coordinates in Z[theta] written as integer polynomials, if m is odd or zero and m divides g(2) for every integer polynomial g vanishing at theta, a direction whose values at 2 sum to a multiple of m and are not all congruent modulo m never reaches a vertex or the centre under the backward face reading; if instead m divides g(-1) for every such g, a direction whose values at -1 are pairwise incongruent modulo m never reaches a point with two equal coordinates, and one whose values at -1 are not all congruent never reaches the centre.",
        H("Residue obstructions to finite addresses on a face"),
        Blocks(
            Paragraph(Text(
                "The backward face reading faceStep theta of the mirror-line module takes the corner step (x, y, z) -> (x - y - z, theta y, theta z), or its analogue at the second or third coordinate, when one coordinate is at least the sum of the other two, and otherwise the central step (x, y, z) -> (x + y - z, y + z - x, z + x - y). " +
                "A direction has a finite address when the reading reaches a vertex, where two coordinates vanish, or the centre, where all three are equal. " +
                "This module follows the reading through residues. Let A be a subring of R and phi : A -> k a ring homomorphism into a commutative ring k. Two residues of theta give an invariant. " +
                "First, let phi(theta) = 2. If the residues of the coordinates sum to zero, every step multiplies the residue triple by 2, or by -2 together with a cyclic rotation, so the sum stays zero. " +
                "A vertex has all three residues zero and the centre has three equal residues; when 2 is not a zero divisor in k, neither can be reached from a triple that is not of that kind. " +
                "Second, let phi(theta) = -1. Then (1, 1, 1) is a common eigen-direction of the corner steps and the central step, and the cyclic differences (phi(y) - phi(z), phi(z) - phi(x), phi(x) - phi(y)) evolve on their own: a corner step exchanges two of them and multiplies all three by -1, and the central step rotates them and multiplies them by -2. " +
                "A vertex and the centre both have two equal coordinates, so when 2 is not a zero divisor, a direction whose residues are pairwise distinct never reaches a point with two equal coordinates, and one whose residues are not all equal never reaches the centre. No hypothesis on the coordinate sum is needed here. " +
                "Neither family of theorems implies the other: phi(theta) = 2 and phi(theta) = -1 hold together only when 3 = 0 in k. For m = 3 the divisibility hypotheses of the two integer criteria coincide, since 2 and -1 are congruent modulo 3. " +
                "No positivity or order hypothesis is used: the arguments do not depend on which branch the reading takes. " +
                "The ring k is any commutative ring, so prime-power moduli such as Z/9 are covered; A is a subring of R because faceStep is defined over R and the coordinates need residues. " +
                "The integer criteria take k = Z/m with m odd or m = 0, where Z/0 = Z, and coordinates in Z[theta], written as values x(theta), y(theta), z(theta) of integer polynomials; integer directions are the constant polynomials.")),
            Paragraph(Text(
                "For theta = 2 the face reading is the repeated midpoint subdivision, and the theorems below contain the classical fact that its vertices are dyadic points, in the form of a denominator obstruction modulo every odd number. " +
                "The edge analogue for rational constants is the frozen theorem edgeVertex_num_add_den of the edge subdivision module, where the numerator plus the denominator of a vertex is coprime to every odd divisor of 2p - q. " +
                "For theta = 1 the reading is, up to scaling and a cyclic relabelling of the coordinates, the Reverse multidimensional continued fraction algorithm studied by Arnoux and Labbe (arXiv:1508.07814): Arnoux-Rauzy steps outside the central cone and the map (x, y, z) -> (-x + y + z, x - y + z, x + y - z) on it; the criteria below say nothing there, since phi(1) = 2 forces 1 = 0 in k, and phi(1) = -1 forces 2 = 0 in k, which together with the condition on 2 forces k = 0. " +
                "No source stating either residue invariant for the parametrised face subdivision was found; the statements are derived in this repository.")),
            Describe.Lean(
                DescribeId.Create("face-residue-rotation"),
                DeclarationHandle.Create(Module + "rot"),
                H("Cyclic rotation of a triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "rot (a, b, c) = (c, a, b). The central step acts on residue triples with zero sum as multiplication by -2 followed by one rotation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("face-residue-cyclic-differences"),
                DeclarationHandle.Create(Module + "cyclicDiff"),
                H("Cyclic differences of a triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "cyclicDiff (a, b, c) is the triple (b - c, c - a, a - b), indexed by positions 0, 1, 2. Only subtraction is used. " +
                    "When phi(theta) = -1, the residues of the coordinates enter the second family of theorems only through their cyclic differences."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("face-residue-evolution"),
                DeclarationHandle.Create(Module + "exists_residue_eq"),
                H("The exact evolution of the residues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2 and phi(x) + phi(y) + phi(z) = 0. " +
                        "For every natural number n there are x', y', z' in A and a natural number j such that n steps of faceStep theta carry (x, y, z) to (x', y', z'), phi(x') + phi(y') + phi(z') = 0, " +
                        "and (phi(x'), phi(y'), phi(z')) = (-1)^j 2^n rot^j (phi(x), phi(y), phi(z)); here j counts the central steps.")),
                    Paragraph(Text(
                        "The proof is induction on n. A corner step at the first coordinate gives (x - y - z, theta y, theta z), which lies in A; since the residues sum to zero, x - y - z has residue 2 phi(x), and the other two residues are multiplied by phi(theta) = 2. " +
                        "The corner steps at the second and third coordinates are the same with the roles exchanged. " +
                        "The central step gives (x + y - z, y + z - x, z + x - y), whose residues are (-2 phi(z), -2 phi(x), -2 phi(y)) when the sum vanishes, that is -2 times one rotation. " +
                        "Both steps keep the residue sum at zero.")),
                    Paragraph(Text(
                        "No hypothesis on 2 in k is needed: the formula holds also when 2 is zero or a zero divisor in k. " +
                        "The hypothesis phi(theta) = 2 cannot be dropped: for theta = 3 and k = Z/5 the direction (3, 1, 1), whose coordinate sum is 5, reaches the centre (3, 3, 3) in three steps, and the equal residues (3, 3, 3) are not of the form (-1)^j 2^3 times a rotation of (3, 1, 1); indeed their sum 9 is not 0 modulo 5. " +
                        "The zero-sum hypothesis cannot be dropped either: for theta = 2 and k = Z/5 the direction (4, 1, 1) goes to (2, 2, 2) in one step, and (2, 2, 2) is not (-1)^j 2 times a rotation of (4, 1, 1). " +
                        "Both orbits are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-vertex"),
                DeclarationHandle.Create(Module + "faceStep_not_isVertex_of_residue"),
                H("Residues that sum to zero and are not all zero never reach a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2, phi(x) + phi(y) + phi(z) = 0, and phi(x), phi(y), phi(z) not all zero. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) do not give a vertex. " +
                        "By the evolution formula the point after n steps has coordinates x', y', z' in A. At a vertex two of them are 0 in R, hence 0 in A, so two residues vanish and the third equals the residue sum, which is zero. " +
                        "Cancelling the factor (-1)^j 2^n, which is possible because 2 is not a zero divisor, shows that the rotated initial residues vanish, and the rotation only permutes the entries.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The residue 2: for theta = 1 and k = Z/3 the direction (0, 1, 2) has residues summing to zero and not all zero, and reaches the vertex (0, 0, 1) in two steps, (0, 1, 2) -> (0, 1, 1) -> (0, 0, 1); this is compile-checked. " +
                        "The condition on 2: for k = Z/2, theta = 2 and the direction (1, 1, 0), all other hypotheses hold, and one corner step gives the vertex (0, 2, 0); this is compile-checked. " +
                        "The zero-sum condition: for theta = 2 and k = Z/5 the direction (1, 0, 0) is itself a vertex. " +
                        "The condition that the residues are not all zero: (5, 0, 0) is a vertex whose residues modulo 5 all vanish. " +
                        "The last two are observations at n = 0, compile-checked as well. " +
                        "These checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-centre"),
                DeclarationHandle.Create(Module + "faceStep_not_isCentre_of_residue"),
                H("Residues that sum to zero and are not all equal never reach the centre"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2, phi(x) + phi(y) + phi(z) = 0, and phi(x), phi(y), phi(z) not all equal. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) do not give the centre. " +
                        "At the centre the coordinates x', y', z' of the evolution formula are equal in R, hence in A, so their residues are equal. " +
                        "The differences of the rotated initial residues are annihilated by (-1)^j 2^n, hence vanish, and undoing the rotation shows that the initial residues are equal.")),
                    Paragraph(Text(
                        "The vertex theorem and this one have different conclusions and different hypotheses, and neither implies the other. " +
                        "The residue 2: for theta = 3 and k = Z/5 the direction (3, 1, 1) has residues summing to zero and not all equal, and reaches the centre (3, 3, 3) in three steps. " +
                        "The condition on 2: for k = Z/2 and theta = 2 the direction (4, 1, 1) has residues (0, 1, 1), which sum to zero and are not all equal, and one corner step gives the centre (2, 2, 2). " +
                        "The zero-sum condition: for theta = 2 and k = Z/5 the direction (4, 1, 1) has residues not all equal and reaches the centre (2, 2, 2) after one step. " +
                        "The condition that the residues are not all equal: (1, 1, 1) is the centre, and its residues sum to zero modulo 3. " +
                        "These examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-integer-form"),
                DeclarationHandle.Create(Module + "faceStep_not_terminal_of_dvd_eval_two"),
                H("An integer criterion: no finite address for directions with sum divisible by m"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let theta be real and m a natural number, odd or zero, such that m divides g(2) for every integer polynomial g with g(theta) = 0. " +
                        "Let x, y, z be integer polynomials with m dividing x(2) + y(2) + z(2), and not both m | x(2) - y(2) and m | y(2) - z(2). " +
                        "Then for every natural number n, n steps of faceStep theta from (x(theta), y(theta), z(theta)) give neither a vertex nor the centre. " +
                        "Integer directions are the case of constant polynomials; general polynomials give the directions with coordinates in Z[theta]. " +
                        "The image of evaluation at theta from Z[X] to R is a subring A of R. " +
                        "The map p -> p(2) mod m from Z[X] to Z/m kills the kernel of evaluation at theta by hypothesis, so it descends to a ring homomorphism phi : A -> Z/m with phi(p(theta)) = p(2) mod m for every integer polynomial p, in particular phi(theta) = 2. " +
                        "For m odd or zero, 2 is not a zero divisor in Z/m, where Z/0 = Z. Residues not all congruent are in particular not all zero, so the vertex and centre theorems apply.")),
                    Paragraph(Text(
                        "For m = 0 the hypothesis on theta says that every integer polynomial vanishing at theta vanishes at 2; it holds for every transcendental theta. " +
                        "A non-vacuous instance: theta = 2, m = 0 and the direction (2, -1, -1), whose sum is 0 and whose coordinates are not all equal; this is compile-checked.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The divisibility hypothesis on theta: for theta = 3 and m = 5 the direction (3, 1, 1) has coordinate sum 5 and coordinates not all congruent, and reaches the centre (3, 3, 3) in three steps. " +
                        "The condition that m is odd or zero: the theorem fails for every even m > 0. Take theta = m + 2, so that m divides g(2) for every integer polynomial g vanishing at theta by the factor theorem, and the direction (m/2, m/2, 0), whose sum is m and whose coordinates are not all congruent modulo m; one corner step gives the vertex (0, theta m/2, 0). " +
                        "The instance m = 4, theta = 6, (2, 2, 0) -> (0, 12, 0) is compile-checked, as is the instance m = 2, theta = 2, (1, 1, 0) -> (0, 2, 0), where every integer polynomial vanishing at 2 has g(2) = 0. " +
                        "For m = 1 the congruence hypothesis cannot be satisfied. " +
                        "Divisibility of the sum: for theta = 2 and m = 5 the direction (1, 0, 0) is a vertex. " +
                        "Coordinates not all congruent: (1, 1, 1) is the centre with sum divisible by 3. " +
                        "The hypotheses are satisfiable: for theta = 2 and m = 5 the direction (3, 1, 1) satisfies all of them, so it has no finite address. These examples are compile-checked; the checks are not part of the module.")),
                    Paragraph(Text(
                        "Remark, derived by hand and not proved in the module: if P is a primitive integer polynomial, irreducible over Q, with P(theta) = 0, then by Gauss's lemma every integer polynomial vanishing at theta is P times an integer polynomial, so the hypothesis holds for every odd divisor m of P(2). " +
                        "For theta = 1 / lam with lam an algebraic integer whose minimal polynomial f = sum c_i x^i has degree n, P is the reversal of f and P(2) = sum c_i 2^(n - i), an odd integer. " +
                        "For example, for a real root lam of x^6 + x^4 - 1 (there are two, of opposite signs, and both work) this gives P(2) = -59 up to sign, so the mirror-line direction (57, 1, 1) has no finite address.")),
                    Paragraph(Text(
                        "Not stated here: the one-dimensional analogue for the mirror-line reading mirrorStep, which has no consumer, and the edge analogue, which would extend edgeVertex_num_add_den from rational constants to arbitrary fields."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-difference-evolution"),
                DeclarationHandle.Create(Module + "exists_cyclicDiff_eq"),
                H("The exact evolution of the residue differences at residue -1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = -1. " +
                        "For every natural number n there are x', y', z' in A, a natural number j and a permutation sigma of the three positions such that n steps of faceStep theta carry (x, y, z) to (x', y', z') and, for every position i, " +
                        "cyclicDiff (phi(x'), phi(y'), phi(z')) at i equals (-1)^n 2^j times cyclicDiff (phi(x), phi(y), phi(z)) at sigma(i); here j counts the central steps.")),
                    Paragraph(Text(
                        "The proof is induction on n. A corner step sends (1, 1, 1) to (-1, theta, theta), whose residues are -(1, 1, 1), and the central step fixes (1, 1, 1); so (1, 1, 1) is a common eigen-direction when phi(theta) = -1. " +
                        "On the cyclic differences of the residues, a corner step exchanges two of them and multiplies all three by -1, and the central step rotates them and multiplies them by -2; the permutation sigma records the exchanges and rotations. " +
                        "There is no hypothesis on 2 in k and none on the coordinate sum. " +
                        "The residue -1 cannot be dropped: for theta = 2 and k = Z/5 the direction (5, 1, 2) goes to (2, 2, 4) in one step; the cyclic differences of the residues of (2, 2, 4) contain 0, while those of (5, 1, 2) are (4, 2, 4) modulo 5, and plus or minus 2^j times a permutation of them never contains 0. " +
                        "The orbit and the residue computations are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-mirror-line"),
                DeclarationHandle.Create(Module + "faceStep_coord_ne_of_residue_neg_one"),
                H("Pairwise distinct residues never reach two equal coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = -1 and phi(x), phi(y), phi(z) pairwise distinct. " +
                        "Then for every natural number n, the three coordinates of n steps of faceStep theta from (x, y, z) are pairwise distinct. " +
                        "The initial cyclic differences of the residues are nonzero. By the evolution of the differences, each final difference is (-1)^n 2^j times an initial one, and cancelling this factor, which is possible because 2 is not a zero divisor, shows that the final differences are nonzero. " +
                        "Two coordinates equal in R are equal in A and would give a zero difference.")),
                    Paragraph(Text(
                        "A vertex and the centre both have two equal coordinates, so the conclusion implies that no iterate is a vertex or the centre, and it is stronger: no iterate lies on a mirror line. No separate vertex statement is made.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The residue -1: for theta = 2 and k = Z/5 the direction (5, 1, 2) has pairwise distinct residues and goes to (2, 2, 4) in one step. " +
                        "The condition on 2: for k = Z/4 and theta = 3, whose residue is -1, the direction (4, 1, 2) has pairwise distinct residues and reaches (21, 3, 3) after five steps. " +
                        "Pairwise distinct residues: (1, 1, 2) has two equal coordinates already at n = 0. " +
                        "These examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-centre-neg-one"),
                DeclarationHandle.Create(Module + "faceStep_not_isCentre_of_residue_neg_one"),
                H("Residues not all equal never reach the centre at residue -1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = -1 and phi(x), phi(y), phi(z) not all equal. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) do not give the centre. " +
                        "At the centre all three final cyclic differences vanish; cancelling (-1)^n 2^j shows that all initial differences vanish, so the initial residues are equal.")),
                    Paragraph(Text(
                        "This theorem and the previous one do not imply each other: the hypothesis here is weaker and so is the conclusion. " +
                        "On a mirror line (a, b, b) two residues coincide, so the previous theorem does not apply there, while this one does when phi(a) differs from phi(b).")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The residue -1: for theta = 2 and k = Z/5 the direction (4, 1, 1) has residues not all equal and goes to the centre (2, 2, 2) in one step. " +
                        "The condition on 2: for k = Z/4 and theta = 3 the direction (3, 1, 1) has residues not all equal and reaches the centre (3, 3, 3) after three steps. " +
                        "Residues not all equal: (1, 1, 1) is the centre at n = 0. " +
                        "These examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-integer-mirror-line"),
                DeclarationHandle.Create(Module + "faceStep_coord_ne_of_dvd_eval_neg_one"),
                H("An integer criterion at -1: pairwise incongruent directions avoid the mirror lines"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let theta be real and m a natural number, odd or zero, such that m divides g(-1) for every integer polynomial g with g(theta) = 0. " +
                        "Let x, y, z be integer polynomials whose values x(-1), y(-1), z(-1) are pairwise incongruent modulo m. " +
                        "Then for every natural number n, the three coordinates of n steps of faceStep theta from (x(theta), y(theta), z(theta)) are pairwise distinct; in particular the direction has no finite address. " +
                        "Integer directions are the case of constant polynomials, where the condition reads: x, y, z pairwise incongruent modulo m. " +
                        "As for the criterion at 2, the map p -> p(-1) mod m descends along evaluation at theta to a ring homomorphism phi from the image A of Z[X] to Z/m with phi(p(theta)) = p(-1) mod m, in particular phi(theta) = -1; " +
                        "2 is not a zero divisor in Z/m because m is odd or zero, and incongruent values have distinct residues, so the theorem on pairwise distinct residues applies.")),
                    Paragraph(Text(
                        "For m = 0 the hypothesis on theta says that every integer polynomial vanishing at theta vanishes at -1, which holds for every transcendental theta. " +
                        "So for transcendental theta an integer direction with pairwise distinct coordinates never reaches a point with two equal coordinates. " +
                        "A non-vacuous m = 0 instance with an algebraic multiplier is theta = -1 and the direction (1, 2, 3); it is compile-checked.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The divisibility hypothesis on theta: for theta = 2 and m = 5 the direction (5, 1, 2) is pairwise incongruent modulo 5 and goes to (2, 2, 4) in one step. " +
                        "The condition that m is odd or zero: for m = 2 the hypothesis cannot be satisfied, since there are no three pairwise incongruent classes modulo 2, and the theorem fails for every even m >= 4. " +
                        "Take theta = m - 1, so that m divides g(-1) for every integer polynomial g vanishing at theta by the factor theorem, and the direction ((m + 6)/2, (m + 4)/2, 2), pairwise incongruent modulo m; the central step gives (m + 3, 1, 3), and a corner step then gives (m - 1, m - 1, 3(m - 1)). " +
                        "The instances m = 4, theta = 3, (5, 4, 2) -> (7, 1, 3) -> (3, 3, 9) and m = 6, theta = 5, (6, 5, 2) -> (5, 5, 15) are compile-checked, as is the earlier instance m = 4, theta = 3, where the direction (4, 1, 2) reaches (21, 3, 3) after five steps. " +
                        "For m = 1 the congruence hypothesis cannot be satisfied. " +
                        "Pairwise incongruence: (1, 1, 2) has two equal coordinates at n = 0. " +
                        "The hypotheses are satisfiable: for theta = 4 and m = 5 the direction (1, 2, 3) satisfies all of them, and so does the direction (theta, 1, 0) with coordinates in Z[theta]. " +
                        "There is no hypothesis on the coordinate sum, on positivity or on order. " +
                        "These examples, including the divisibility hypotheses for the multipliers used, are compile-checked; the checks are not part of the module.")),
                    Paragraph(Text(
                        "Remark, derived by hand and by a finite computation, not proved in the module: why exactly the residues 2 and -1. With theta replaced by a residue c, the corner steps and the central step are four linear maps of k^3. " +
                        "The eigen-directions of the central step are (1, 1, 1) and, when k contains a primitive cube root of unity w, (1, w, w^2) and (1, w^2, w); (1, 1, 1) is an eigen-direction of the corner steps if and only if c = -1, the other two if and only if c = 2; the only common invariant plane is the zero-sum plane at c = 2. " +
                        "For every prime 3 <= p <= 37 and every nonzero c in F_p, an enumeration of the connected components of the four maps on the projective plane over F_p finds more than one component only for c = 2 and c = -1; for the primes 3 <= p <= 13 and c in the quadratic extension of F_p outside F_p there is always a single component.")),
                    Paragraph(Text(
                        "Remark on use, derived by hand and not proved in the module: for theta = 1 / lam with lam an algebraic integer whose minimal polynomial f has degree n, the primitive minimal polynomial of theta takes the value plus or minus f(-1) at -1. " +
                        "By Gauss's lemma the theorem applies with m = p for every odd prime p dividing f(-1), and the direction (1, 2, 3), whose coordinates are pairwise incongruent modulo every odd prime, then has no finite address. " +
                        "For example, x^3 + x - 1 has f(-1) = -3. " +
                        "So a constant for which every rational direction has a finite address needs both 2 lam - 1 a unit, by the criterion at 2, and f(-1) = plus or minus 2^a, by this criterion. " +
                        "For the golden, silver and tribonacci constants, with f = x^2 + x - 1, x^2 + 2x - 1 and x^3 + x^2 + x - 1, the values f(-1) are -1, -2 and -2; they pass both tests, so neither criterion applies to them."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-integer-centre-neg-one"),
                DeclarationHandle.Create(Module + "faceStep_not_isCentre_of_dvd_eval_neg_one"),
                H("An integer criterion at -1: directions not all congruent avoid the centre"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let theta be real and m a natural number, odd or zero, such that m divides g(-1) for every integer polynomial g with g(theta) = 0. " +
                        "Let x, y, z be integer polynomials whose values x(-1), y(-1), z(-1) are not all congruent modulo m. " +
                        "Then for every natural number n, n steps of faceStep theta from (x(theta), y(theta), z(theta)) do not give the centre. " +
                        "Integer directions are the case of constant polynomials. " +
                        "The proof is the same descent as for the previous theorem, followed by the theorem on residues not all equal at residue -1. " +
                        "On a mirror line (a, b, b) with a and b incongruent modulo m this criterion applies and the previous one does not. " +
                        "For m = 0 and transcendental theta it says that an integer direction with coordinates not all equal never reaches the centre.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The divisibility hypothesis on theta: for theta = 2 and m = 5 the direction (4, 1, 1) is not all congruent modulo 5 and goes to the centre (2, 2, 2) in one step. " +
                        "The condition that m is odd or zero: the theorem fails for every even m > 0. Take theta = m - 1 and the direction ((m + 2)/2, (m + 2)/2, 1), not all congruent modulo m; the central step gives (m + 1, 1, 1), and a corner step then gives the centre (m - 1, m - 1, m - 1). " +
                        "The instance m = 4, theta = 3, (3, 3, 1) -> (5, 1, 1) -> (3, 3, 3) is compile-checked, as is the earlier instance m = 4, theta = 3, where (3, 1, 1) reaches the centre (3, 3, 3) after three steps. " +
                        "For m = 1 the congruence hypothesis cannot be satisfied. " +
                        "Coordinates not all congruent: (1, 1, 1) is the centre at n = 0. " +
                        "These examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem))));
}
