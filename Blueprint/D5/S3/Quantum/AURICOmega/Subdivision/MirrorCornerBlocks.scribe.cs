using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorCornerBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorCornerBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If c t^n = sum_{i<n} a_i t^i with c nonzero, a_i >= 0 and t > 0, then every complex z with the same relation has |z| <= t, with z = t when |z| = t and a_{n-1} > 0. For an algebraic integer lam in (0, 1) a run of j >= 1 corner steps of the mirror-line reading never joins two rationals. If a positive algebraic integer lam satisfies x (rho + 2 sum_{i<j} lam^(i+1) + 3 lam^(j+1)) = 2 lam^j with rational x and rho >= 0, or a nonzero algebraic integer lam takes a rational start above 2 to a rational by one corner step, one further step and a run of corner steps, then Q(lam) has a real embedding sigma with lam sigma(lam) >= 1 and every other conjugate of lam is sigma(lam), lam or of modulus less than lam.",
        H("Corner runs and the dominant conjugate"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "The trivial list consists of q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2; a rational start that reaches 1 or 2 but is not on the list has a non-trivial address. " +
                "The module MirrorIntegralExceptions gives algebraic integers lam in (0, 1) with non-trivial addresses of the shape corner, central, corner, ..., corner. " +
                "This module goes the other way: it shows which address shapes are impossible and which conjugates a given shape forces.")),
            Paragraph(Text(
                "Mechanism. A polynomial with one sign change, c y^n minus a sum of lower terms with non-negative coefficients, has its positive root as a root of largest modulus. " +
                "A run of j >= 1 corner steps from r to rho is the relation lam^j r - 2 (lam + ... + lam^j) = rho, which has this form when rho >= 0 and r != 2; every complex embedding of Q(lam) carries the relation over, so every conjugate of lam has modulus at most lam, and Kronecker's theorem excludes this for an algebraic integer in (0, 1). " +
                "The shape corner, central, corner run gives the key relation x (rho + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                "At each positive root b it factors as (y - b) times a polynomial with one sign change, and the norm of an algebraic integer is a nonzero integer; together these give a real conjugate beta with lam beta >= 1. " +
                "If the second step is a corner step as well, the whole run is a corner run, and the corner-run bound applies.")),
            Paragraph(Text(
                "Literature. The bound of the first theorem is Cauchy's bound for the zeros of a polynomial: all zeros lie in the disc whose radius is the positive root of the comparison polynomial (M. Marden, Geometry of Polynomials, 2nd ed., Mathematical Surveys 3, American Mathematical Society, 1966, Section 27, Theorem (27,1)). " +
                "The equality case of the second theorem is the standard equality analysis of the same triangle-inequality argument; no precise source for it was located. " +
                "No novelty is claimed for either, and they are stated here because the pinned library does not contain them. " +
                "Kronecker's theorem on algebraic integers whose conjugates all lie in the closed unit disc is used from the pinned library. " +
                "In the literature on beta-expansions finite expansions force the base to be a Pisot number (Frougny and Solomyak, Finite beta-expansions, Ergodic Theory Dynam. Systems 12 (1992), 713-723), a phenomenon of the same kind. " +
                "No source stating the corner-run statements and the statement on one corner step, one further step and a corner run for this mirror-line reading was found; not finding a source does not show that none exists. " +
                "They are derived in this repository, and no claim of priority is made.")),
            Describe.Lean(
                DescribeId.Create("mirror-corner-dominant-root"),
                DeclarationHandle.Create(Module + "norm_le_of_dominant_root"),
                H("The positive root has the largest modulus"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c != 0, a_i >= 0 for i < n and t > 0 with c t^n = a_0 + a_1 t + ... + a_(n-1) t^(n-1). Then every complex z with c z^n = a_0 + a_1 z + ... + a_(n-1) z^(n-1) has |z| <= t. " +
                        "The real relation forces c > 0, since its right side is non-negative. If s = |z| > t, the triangle inequality gives c s^n <= sum a_i s^i, while s^i t^n < t^i s^n for i < n gives t^n sum a_i s^i < s^n sum a_i t^i = c s^n t^n when some a_i > 0; if all a_i vanish then c t^n = 0, which is impossible.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "c != 0: for c = 0 and all a_i = 0 every z satisfies the relation. " +
                        "The signs of the a_i: z^2 = -3 z + 4 holds at t = 1 and at z = -4. " +
                        "t > 0: for c = 1, n = 2 and (a_0, a_1) = (0, 1) the relation z^2 = z holds at t = 0 and at z = 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-corner-dominant-eq"),
                DeclarationHandle.Create(Module + "eq_of_dominant_root_of_norm_eq"),
                H("The equality case"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the same relations, with a_i >= 0 for i < n, n >= 1 and a_(n-1) > 0, a complex z with |z| = t equals t. No hypothesis on c and no sign of t is assumed: |z| = t gives t >= 0, and for t = 0 the root z is 0. " +
                        "Multiplying the relation for z by conj(z)^n and taking real parts gives c t^(2n) = sum a_i Re(z^i conj(z)^n), and each term is at most a_i t^(i+n); the real relation turns this into equality term by term. " +
                        "For t > 0 the term i = n - 1 is a_(n-1) t^(2n-2) Re(conj z), so Re z = t and z = t.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "n >= 1: for n = 0, c = 0, a_0 = 1 (so that a_(n-1) = a_0 > 0 with natural subtraction), t = 1 and z = -1 both relations read 0 = 0. " +
                        "a_i >= 0: for c = 1, n = 3 and (a_0, a_1, a_2) = (1, -1, 1) the relation z^3 = 1 - z + z^2 holds at t = 1 and at z = i. " +
                        "a_(n-1) > 0: z^2 = 1 holds at t = 1 and at z = -1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-corner-relation-conj"),
                DeclarationHandle.Create(Module + "corner_relation_conj"),
                H("A corner run dominates the conjugates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0, j >= 1 and rationals r != 2, rho >= 0 with lam^j r - 2 (lam + ... + lam^j) = rho, the relation of a run of j corner steps from r to rho. " +
                        "Then every ring homomorphism tau : Q(lam) -> C sends lam to lam or to a number of modulus less than lam. No integrality or size hypothesis on lam is used. " +
                        "The relation reads (r - 2) lam^j = rho + 2 lam + ... + 2 lam^(j-1); the right side is non-negative and r != 2, so r > 2. " +
                        "tau fixes rationals, so tau(lam) satisfies the same relation, and the two theorems above apply with c = r - 2, a_0 = rho and a_i = 2 for 1 <= i < j. " +
                        "For j = 1 the coefficient a_0 = rho is positive, since rho = 0 would give (r - 2) lam = 0.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "Without rho >= 0: lam = 2 - sqrt 2, j = 2, r = 5/2 and rho = -1 satisfy the relation, and the conjugate 2 + sqrt 2 is larger than lam. " +
                        "Without r != 2: for r = 2, j = 1 and rho = 0 the relation holds for every lam. " +
                        "Without j >= 1: for j = 0 the relation is r = rho, which holds for lam = sqrt 2, and the embedding sending sqrt 2 to -sqrt 2 satisfies neither alternative. " +
                        "Without lam > 0: lam = 1 - sqrt 2, j = 2, r = 3 and rho = 1 satisfy the relation; the inclusion satisfies the first alternative, but the conjugate embedding sends lam to 1 + sqrt 2, which is not lam and has modulus larger than lam."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-corner-relation-iff"),
                DeclarationHandle.Create(Module + "corner_relation_iff"),
                H("Corner relations for algebraic integers in (0, 1)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be an algebraic integer in (0, 1) and r, rho rationals with rho >= 0. " +
                        "Then lam^j r - 2 (lam + ... + lam^j) = rho holds exactly when j = 0 and r = rho, or j = 1, rho = 0 and r = 2. " +
                        "For j >= 1 and r = 2 the relation reads -2 (lam + ... + lam^(j-1)) = rho >= 0, which forces j = 1 and rho = 0. " +
                        "For j >= 1 and r != 2 the previous theorem puts every conjugate of lam in the closed unit disc; Q(lam) is a number field and lam a nonzero algebraic integer, so Kronecker's theorem makes lam a root of unity, which contradicts 0 < lam < 1.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "Integrality: for lam = 1/2 the start 4 reaches 1 in one corner step. " +
                        "lam < 1: for lam = 1 the start 3 reaches 1 in one corner step, and for lam = 1 + sqrt 2 the start 3 reaches 1 in two corner steps. " +
                        "lam > 0: for lam = 0, j = 1, r = 5 and rho = 0 the relation holds, but neither alternative does. " +
                        "rho >= 0: the example lam = 2 - sqrt 2, j = 2, r = 5/2, rho = -1 above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-corner-run-irrational"),
                DeclarationHandle.Create(Module + "corner_run_irrational"),
                H("A corner run from a rational start ends at an irrational"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be an algebraic integer in (0, 1), r rational and j >= 1. If the first j points of the orbit of r are above 2, then the point after j steps is irrational. " +
                        "Along a run of corner steps the orbit is lam^j r - 2 (lam + ... + lam^j), by induction on j. " +
                        "The point after the run is lam times a number above 2, hence positive; if it were a rational rho, the previous theorem would give j = 0 or rho = 0. " +
                        "So a run of corner steps never joins two rationals.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "The hypotheses on lam, by the same examples as for the previous theorem: lam = 1/2 with the start 4, lam = 1 with the start 3, lam = 1 + sqrt 2 with the start 3. " +
                        "j >= 1: for j = 0 the point is the rational start itself. " +
                        "The run hypothesis: the start r = 1 takes a central step to 2 / 1 - 1 = 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-key-roots"),
                DeclarationHandle.Create(Module + "key_relation_roots"),
                H("Roots of the key relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 and rho >= 0 be real with x (rho + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                        "Then the same relation has a real root beta >= lam such that every complex root z is beta, lam, or of modulus less than lam. No integrality is used. " +
                        "The bracket is positive at lam, so x > 0. At every positive root b the key polynomial factors as (y - b) (3 x y^j - sum_(i<j) a_i y^i) with a_i = x (rho + 2 (b + ... + b^i)) / b^(i+1) >= 0; comparing coefficients, the coefficient of y^j matches exactly because b is a root. " +
                        "If the cofactor at lam has a positive root above lam, that root is beta, and the cofactor at beta has the positive root lam, so the first two theorems bound the other roots. " +
                        "Otherwise beta = lam: a root z != lam with |z| >= lam would make the cofactor at lam non-positive at |z| and positive for large arguments, and the intermediate value theorem would give a positive root t >= |z| >= lam, so t = |z| = lam and the equality case gives z = lam. " +
                        "For j = 0 the cofactor is the constant 3 x, which has no root; for j = 1 and rho = 0 it is 3 x y, whose only root is 0. In both cases beta = lam.")),
                    Paragraph(Text(
                        "The hypotheses are needed (exact hand computations, not compiled). " +
                        "rho >= 0: for (x, rho, j) = (-1/7, -1, 2) the relation, multiplied by -7, is 3 y^3 + 16 y^2 + 2 y - 1 = (3 y + 1)(y^2 + 5 y - 1) = 0; at lam = (sqrt 29 - 5)/2 the other roots -1/3 and (-sqrt 29 - 5)/2 are below lam and of larger modulus, so no beta exists. " +
                        "lam > 0: for (x, rho, j) = (-1, 1, 1) the relation is 3 y^2 + 4 y + 1 = 0 with roots -1/3 and -1; at lam = -1/3 the other root is below lam and of larger modulus."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-key-conj"),
                DeclarationHandle.Create(Module + "key_relation_conj"),
                H("A real conjugate from the key relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 be an algebraic integer and x, rho rationals with rho >= 0 and x (rho + 2 (lam + ... + lam^j) + 3 lam^(j+1)) = 2 lam^j. " +
                        "Then Q(lam) has a ring homomorphism sigma into R with lam sigma(lam) >= 1, and every complex embedding sends lam to sigma(lam), to lam, or to a number of modulus less than lam. " +
                        "Neither lam < 1 nor x > 0 is assumed; the latter follows from the relation. When lam < 1, sigma(lam) >= 1 / lam > 1: exactly one conjugate lies outside the closed disc of radius lam, and it is a real number above 1. " +
                        "Every complex embedding carries the relation, so the previous theorem places each conjugate. The norm of lam is a nonzero integer and equals the product of the conjugates, so the product of their moduli is at least 1. " +
                        "If some embedding sends lam to beta != lam, beta is a real root of the minimal polynomial and defines a real embedding sigma; for lam < 1 the product is at most lam beta. Otherwise the product is at most lam, so lam >= 1 and sigma is the inclusion.")),
                    Paragraph(Text(
                        "The hypotheses are needed (exact hand computations, not compiled). " +
                        "Integrality: lam = 1/2, j = 0, rho = 1 and x = 4/5 satisfy the relation, and the only embedding gives lam sigma(lam) = 1/4. " +
                        "lam > 0: lam = 1 - sqrt 2, the negative root of y^2 - 2 y - 1, satisfies the relation for (x, rho, j) = (4/21, 5/2, 2), and the two real embeddings give lam sigma(lam) = 3 - 2 sqrt 2 and -1. " +
                        "rho >= 0: the example (x, rho, j) = (-1/7, -1, 2) of the previous theorem. " +
                        "The bound lam sigma(lam) >= 1 is attained: the smaller root of y^2 - 3 y + 1 satisfies the relation for (x, rho, j) = (3/16, 1/3, 2), and the product of the two roots is 1.")),
                    Paragraph(Text(
                        "Relation to the integer family. The module MirrorIntegralExceptions states in prose, by a Rouche estimate on the unit circle that is not formalised, that its multipliers M gamma rho N have a real conjugate above 1 under an inequality on the parameters. " +
                        "This theorem proves and strengthens that remark for every positive algebraic integer satisfying the key relation, with no inequality hypothesis and with all other conjugates of modulus less than lam."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-corner-step-run"),
                DeclarationHandle.Create(Module + "corner_step_run_conj"),
                H("One corner step, one further step and a corner run"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam != 0 be an algebraic integer and r, rho rationals with r > 2, so that the orbit of r starts with a corner step to lam (r - 2). " +
                        "If the points after 2, ..., k + 1 steps are above 2 and the point after k + 2 steps is rho, then the conclusion of the previous theorem holds. No sign of rho and no bound on k are assumed. " +
                        "If lam (r - 2) <= 2 the second step is central, to 2 / (lam x) - 1 with x = r - 2. For k >= 1 and lam > 0 the closed form of the corner run gives lam^k (2 / (lam x) - 1) - 2 (lam + ... + lam^k) = rho, and rho is the image of a corner step, hence positive; multiplying by x gives the key relation with j = k - 1. " +
                        "For lam < 0 the second point is below -1, so k = 0. For k = 0 the relation gives lam = 2 / (x (rho + 1)), a rational algebraic integer, hence a nonzero integer; then lam^2 >= 1 and the inclusion satisfies the conclusion. " +
                        "If lam (r - 2) > 2, then lam > 0 and all k + 2 steps are corner steps: for lam < 1 the end point is irrational by the corner-run theorem, which contradicts rho being rational, and for lam >= 1 the corner-run bound with j = k + 2 shows that the inclusion satisfies the conclusion.")),
                    Paragraph(Text(
                        "The hypotheses lam (r - 2) <= 2 and lam > 0 of a first formulation are not needed, and are dropped; the cases they excluded are thin: runs that consist of corner steps only, and negative integers lam. " +
                        "The remaining hypotheses are needed (exact hand computations, not compiled). " +
                        "r > 2: lam = sqrt 2 - 1, r = 1, k = 0 and rho = 1 give the orbit 1, 1, 1, and lam sigma(lam) is 3 - 2 sqrt 2 or -1. " +
                        "Integrality: lam = 1/2, r = 3, k = 0 and rho = 3 give the orbit 3, 1/2, 3, and lam lam = 1/4. " +
                        "lam != 0: for lam = 0, r = 3, k = 0 and rho = -1 the orbit is 3, 0, -1, since division by zero gives 0 in Lean, and the conclusion would need 1 <= 0.")),
                    Paragraph(Text(
                        "Relation to address_of_key of MirrorIntegralExceptions: that theorem goes from the key relation to an address of this shape; this theorem goes from an address of this shape to the key relation and then to the conjugate.")),
                    Paragraph(Text(
                        "Not claimed. The statement that every non-trivial address of an algebraic integer in (0, 1) forces a real conjugate greater than 1 remains open. " +
                        "This module settles corner runs and runs that start with one corner step, one further step and a corner run only; longer first corner runs followed by a central step, or longer central runs, are not treated here, and the proof above uses the signs of the coefficients of the key polynomial, which other shapes do not have."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the two theorems on polynomials with one sign change, the conjugate bound for a corner run, the factorisation of the key relation and the norm estimate carry the content; the characterisation for algebraic integers in (0, 1) adds Kronecker's theorem, the irrationality of corner runs adds the closed form of the run, and the theorem on one corner step, one further step and a corner run adds the branch check, the conversion to the key relation and the integer case.")))));
}
