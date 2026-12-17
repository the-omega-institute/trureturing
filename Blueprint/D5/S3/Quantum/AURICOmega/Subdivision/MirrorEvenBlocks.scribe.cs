using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorEvenBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorEvenBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For words in corner and central steps read backwards, u -> 2 + w u and u -> 2 / (1 + u), two inverse central steps send the closed disc |u (1 - w) - 2| <= 2 into its interior when |w| <= 1 and w != 1. Hence for an even word (blocks of central steps of even length) and 0 <= rho <= 2, every real value read at a point w of the closed unit disc is at most the reading at w = 1; if lam has a conjugate of modulus at least 1, an even word never takes a rational rho in [0, 2] to a rational above that reading at 1 / lam, and if moreover 0 < lam < 1, every orbit from a rational start that takes a corner step and returns to a rational at most 2 has two consecutive corner steps separated by an odd number of central steps.",
        H("Even words and odd central blocks"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "Read backwards with w = 1 / lam, a corner step is u -> 2 + w u and a central step is u -> 2 / (1 + u). " +
                "An even word is a word in corner steps and central steps whose maximal blocks of central steps all have even length. " +
                "This module shows that an orbit of a multiplier in (0, 1) with a conjugate of modulus at least 1 cannot go from a rational, through a corner step, back to a rational at most 2 along a word that is even between its first and last corner step.")),
            Paragraph(Text(
                "Mechanism. For |w| <= 1 and w != 1 let Omega_w be the closed disc |u (1 - w) - 2| <= 2, the disc through 0 with centre 2 / (1 - w). " +
                "An inverse corner step maps Omega_w into itself, since (2 + w u)(1 - w) - 2 = w (u (1 - w) - 2), and two inverse central steps map it into its interior. " +
                "One inverse central step maps Omega_w only into the disc of the conjugate parameter, which is why odd blocks can escape. " +
                "So the backward reading of an even word from a start rho in [0, 2] stays in Omega_w. For |w| = 1 the disc Omega_w meets the real axis exactly in [0, 2], so on the unit circle no real value above 2 is read; " +
                "inside the disc the open mapping theorem moves the largest real value read back to the circle, and an induction on the word shows that the largest real value read on the closed unit disc is the reading at w = 1. " +
                "The arithmetic step uses a conjugate of lam of modulus at least 1: it puts the inverse conjugate in the closed unit disc, where the reading identity still holds.")),
            Paragraph(Text(
                "Literature. The open mapping theorem for analytic functions is used from the pinned library, and so is Kronecker's theorem on algebraic integers all of whose conjugates lie in the closed unit disc, in the reading for algebraic integers below. " +
                "The statements about this map family are derived in this repository. No source stating them was found; not finding a source does not show that none exists. " +
                "Related work: backward readings by Moebius maps are the subject of Moebius number systems (P. Kurka, A symbolic representation of the real Moebius group, Nonlinearity 21, 2008), " +
                "and finiteness of beta-expansions forces arithmetic conditions on the base (C. Frougny and B. Solomyak, Finite beta-expansions, Ergodic Theory and Dynamical Systems 12, 1992; S. Akiyama, Cubic Pisot units with finite beta expansions, in Algebraic Number Theory and Diophantine Analysis, de Gruyter, 2000). " +
                "No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-even-back"),
                DeclarationHandle.Create(Module + "back"),
                H("The backward reading of a word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a field F, w, rho in F and a list of booleans, back w rho l reads l from its last letter to its first, starting at rho: the letter true is a corner step u -> 2 + w u, the letter false a central step u -> 2 / (1 + u), with the field convention 2 / 0 = 0. " +
                    "For lam != 0, if the first steps of the orbit of t under mirrorStep lam are the word l and end at rho, then t = back (1 / lam) rho l: t' = lam (t - 2) gives t = 2 + t' / lam, and t' = 2 / t - 1 gives t = 2 / (1 + t'), also for t = 0 by the convention 2 / 0 = 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-even-word"),
                DeclarationHandle.Create(Module + "EvenWord"),
                H("Even words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "EvenWord is the smallest set of words that contains the empty word, contains true :: l with l, and contains false :: false :: l with l. " +
                    "Equivalently, every maximal block of central steps has even length."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-even-disc"),
                DeclarationHandle.Create(Module + "disc_central_two"),
                H("Two central steps shrink the disc"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let w, u be complex with |w| <= 1, w != 1 and |u (1 - w) - 2| <= 2. Then 1 + u != 0, 1 + 2 / (1 + u) != 0, and the point v = 2 / (1 + 2 / (1 + u)) after two inverse central steps satisfies |v (1 - w) - 2| < 2. " +
                        "With d = 1 - w, which has Re d >= 0 and d != 0, the points u = -1 and u = -3 are outside the disc, so the denominators do not vanish and v = 2 (1 + u) / (3 + u). " +
                        "The strict inequality is a real polynomial inequality in the real and imaginary parts of u and w after clearing |3 + u|^2.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "w != 1: for w = 1 and u = -1 the disc condition reads 2 <= 2 and 1 + u = 0. " +
                        "|w| <= 1: for w = 2 and u = -1 the disc condition reads 1 <= 2 and 1 + u = 0.")),
                    Paragraph(Text(
                        "One central step is not enough (exact hand computation, not compiled): for w = i and u = 2i the start lies on the boundary, |u (1 - w) - 2| = 2; one inverse central step gives 2 / (1 + 2i) with |2 / (1 + 2i) (1 - i) - 2| = 6 sqrt 5 / 5, about 2.68, outside the disc, while two steps give 2 sqrt 13 / 13, about 0.55. " +
                        "For odd blocks one central step maps Omega_w into Omega_conj(w), the disc of the conjugate parameter, so the invariance argument does not carry over."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-back-le"),
                DeclarationHandle.Create(Module + "back_le_of_evenWord"),
                H("The largest real reading on the closed disc is at w = 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let l be an even word and rho real with 0 <= rho <= 2. If back w rho l is a real number t at a complex w with |w| <= 1, then t <= back 1 rho l. " +
                        "By induction on the word, |back w rho l (1 - w) - 2| <= 2 for |w| <= 1, w != 1, with non-vanishing denominators: the start gives |(rho - 2) - rho w| <= 2, a corner step multiplies u (1 - w) - 2 by w, and two central steps are the previous theorem. " +
                        "First, no real t > 2 with t > back 1 rho l is read. The reading is continuous on the closed unit disc and holomorphic inside it; take the largest real value t0 >= t read on the closed disc, at w0. " +
                        "For |w0| < 1 the open mapping theorem gives a larger real value, or a constant reading, which would equal back 1 rho l < t; w0 = 1 gives t0 = back 1 rho l < t; for |w0| = 1, w0 != 1 the squared disc condition reads 2 t0 (t0 - 2)(1 - Re w0) <= 0, impossible for t0 > 2.")),
                    Paragraph(Text(
                        "Then induction on the word. If the word starts with a corner step, back 1 rho l >= 2, so every t above it is above 2. " +
                        "If it starts with two central steps and t <= 2, then t = 2 (1 + u) / (3 + u) with u the reading of the rest; t = 2 is impossible, and v is real exactly when u is real, so u = (3 t - 2) / (2 - t). " +
                        "The induction hypothesis gives u <= U for the rest l', with U = back 1 rho l' >= 0; since t < 2 this reads 3 t - 2 <= U (2 - t), that is t <= 2 (1 + U) / (3 + U), the reading of the whole word at w = 1.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "rho <= 2: for l = C Z Z C (corner, central, central, corner) and rho = 10, w = -23/50 reads 142/25, while back 1 rho l = 56/15. " +
                        "0 <= rho: for the same word and rho = -10, w = 17/30 reads 98/15, while back 1 rho l = 24/5. " +
                        "|w| <= 1: for l = C and rho = 1, w = 2 reads 4 > 3. " +
                        "The word is even: for l = Z C and rho = 1/6, w = 1/2 reads 24/37, while back 1 rho l = 12/19."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-rational"),
                DeclarationHandle.Create(Module + "evenWord_not_rational"),
                H("A conjugate of modulus at least 1 forbids rational readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma an embedding of Q(lam) into C with |sigma(lam)| >= 1, l an even word and r, rho rationals with 0 <= rho <= 2 and back 1 rho l < r. Then back (1 / lam) rho l != r. " +
                        "Ring homomorphisms commute with the backward reading, so an identity back (1 / lam) rho l = r in R holds in Q(lam) and is carried by sigma to back (1 / sigma(lam)) rho l = r. " +
                        "Since |1 / sigma(lam)| <= 1, the previous theorem gives r <= back 1 rho l. " +
                        "No integrality and no bound on lam is assumed; for real lam with |lam| >= 1 the inclusion is such an embedding.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "The conjugate: for lam = 1/2, l = C and rho = 1 the reading is 4 > 3, and the only conjugate has modulus 1/2. " +
                        "The word is even: for lam = 2, l = Z C and rho = 1/6 the reading is 24/37 > 12/19. " +
                        "0 <= rho: for lam = 30/17, l = C Z Z C and rho = -10 the reading is 98/15 > 24/5. " +
                        "rho <= 2: for lam = -50/23, the same word and rho = 10 the reading is 142/25 > 56/15. " +
                        "The strict inequality back 1 rho l < r: for lam = 1, l = C and rho = 1 the reading is 3 = back 1 rho l. " +
                        "A rational r: for lam = 2 - sqrt 2, whose conjugate 2 + sqrt 2 has modulus above 1, l = C and rho = 1 the reading is the real number 3 + sqrt 2 / 2, above back 1 rho l = 3. " +
                        "A rational rho: for the same lam and word, the real start rho = 2 - sqrt 2 in [0, 2] reads 3, while back 1 rho l = 4 - sqrt 2 < 3."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-odd-block"),
                DeclarationHandle.Create(Module + "odd_central_block"),
                H("An orbit between rationals has an odd central block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam < 1 have an embedding sigma of Q(lam) into C with |sigma(lam)| >= 1, q rational and n such that the orbit of q under mirrorStep lam is at a rational rho_n <= 2 after n steps and takes a corner step before step n. " +
                        "Then there are a < c < n with c - a even, the points after a and after c steps above 2, and every point strictly between them at most 2: two consecutive corner steps separated by an odd number c - a - 1 of central steps. " +
                        "Let a be the first and e the last corner step before n. The point r after a steps is rational, since central steps keep rationals, and above 2. " +
                        "The point rho after e + 1 steps is rational, since central steps have rational preimages, and positive, being lam times a number above 0; it is at most 2, either as a point before a central step or as rho_n. " +
                        "If every two adjacent corner steps had an odd index difference, the word l of steps a to e would be even, and the reading identity would give r = back (1 / lam) rho l. " +
                        "Since 1 / lam > 1 and r > 2, the reading on the real axis gives back 1 rho l < r, and the previous theorem excludes the identity.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "The conjugate: for lam = (1 + sqrt 5) / 4, a root of 4 x^2 - 2 x - 1 whose other root is about -0.309, the orbit 6, 1 + sqrt 5, 1 has two adjacent corner steps and no admissible pair; also lam = 1/2 with 4, 1. " +
                        "lam < 1: for lam = 1 + sqrt 2 the orbit 3, 1 + sqrt 2, 1; also lam = 1 with 3, 1. " +
                        "0 < lam: for lam = -1 the orbit 3, -1 has one corner step. " +
                        "A rational end point: for lam = 2 - sqrt 2, q = 28/13 and n = 1 the end point (4 - 2 sqrt 2) / 13 is irrational and there is one corner step before it. " +
                        "A corner step before n: for q = 1 and n = 0 the end point is 1, and no pair a < c < 0 exists. " +
                        "A rational start: for lam = 2 - sqrt 2 the real start 3 + sqrt 2 / 2 reaches 1 after one corner step. " +
                        "rho_n <= 2: for lam = (sqrt 26 - 1) / 5, a root of 5 x^2 + 2 x - 5 whose other root is about -1.22, the orbit 4, (2 sqrt 26 - 2) / 5, (sqrt 26 - 4) / 5, sqrt 26 + 3, 5 returns to the rational 5 after four steps with corner steps at the indices 0 and 3 only, so there is no admissible pair. " +
                        "This multiplier is not an algebraic integer; whether the bound rho_n <= 2 is needed for algebraic integers is not decided.")),
                    Paragraph(Text(
                        "The hypothesis 0 < lam is not replaced by the alternative 0 < lam or 0 < rho_n: for lam <= 0 and a positive end point the hypotheses are contradictory, since after a corner step a non-positive multiplier keeps the orbit non-positive. " +
                        "The parity condition is attained at its minimum: for lam = 2 - sqrt 2 the start 28/13 reaches 2 after five steps, with corner steps at the indices 0, 2, 3 and 4, and the only admissible pair is (a, c) = (0, 2).")),
                    Paragraph(Text(
                        "Reading for algebraic integers. This is a consequence of the theorem, not a separate declaration. " +
                        "For an algebraic integer 0 < lam < 1, Kronecker's theorem (NumberField.Embeddings.pow_eq_one_of_norm_le_one in the pinned library) gives an embedding sigma with |sigma(lam)| > 1, since lam is nonzero and not a root of unity. " +
                        "A rational start off the trivial list q = 1, 4 (-2)^k (q - 1) = q + 2 whose orbit reaches 1 or 2 takes a corner step: an orbit without corner steps does not depend on the multiplier, and the frozen mirrorStep_hits_iff of MirrorLineAddress at multiplier 0 leaves only the trivial list. " +
                        "For lam <= 0 the same frozen theorem leaves only the trivial list. " +
                        "Hence every non-trivial rational address of an algebraic integer lam < 1 contains two consecutive corner steps separated by an odd number of central steps; in particular it has at least two corner blocks, and the step a + 1 between them is central.")),
                    Paragraph(Text(
                        "Not claimed. The statement that every non-trivial address of an algebraic integer in (0, 1) forces a real conjugate greater than 1 remains open. " +
                        "This module shows that an address needs two consecutive corner steps separated by an odd number of central steps, which in particular gives at least two corner blocks. " +
                        "Floating-point readings, not proofs, indicate that for the shapes j >= 2 corner steps, one central step, k corner steps and one corner step, three central steps, k corner steps the address polynomial has non-real roots of modulus at least 1 and no positive real root above lam, so the argument that forces a real conjugate for corner runs and for the shape one corner step, one further step and a corner run does not apply to them."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the disc inequality for two central steps and the bound of real readings by the reading at w = 1 carry the content; the rationality statement adds the transfer to an embedding, and the statement on orbits adds the reading identity, the choice of the first and last corner step and the parity argument.")))));
}
