using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorEvenBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorEvenBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For words in corner and central steps read backwards, u -> 2 + w u and u -> 2 / (1 + u), two inverse central steps send the closed disc |u (1 - w) - 2| <= 2 into its interior when |w| <= 1 and w != 1. Hence for an even word (blocks of central steps of even length), 0 <= rho <= 2 and theta > 1 with back(theta) > 2, no w in the closed unit disc reads back(theta); for an algebraic integer lam in (0, 1) an even word never joins two rationals rho in [0, 2] and r > 2, and every non-trivial rational address of lam has two consecutive corner steps separated by an odd number of central steps.",
        H("Even words and odd central blocks"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "Read backwards with w = 1 / lam, a corner step is u -> 2 + w u and a central step is u -> 2 / (1 + u). " +
                "The trivial list consists of q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2; a rational start that reaches 1 or 2 but is not on the list has a non-trivial address. " +
                "This module shows that such an address cannot consist of corner steps and blocks of central steps of even length only.")),
            Paragraph(Text(
                "Mechanism. For |w| <= 1 and w != 1 let Omega_w be the closed disc |u (1 - w) - 2| <= 2, the disc through 0 with centre 2 / (1 - w). " +
                "A corner step maps Omega_w into itself, since 2 + w u - 2 / (1 - w) = w (u - 2 / (1 - w)), and two inverse central steps map it into its interior. " +
                "One inverse central step maps Omega_w only into the disc of the conjugate parameter, which is why odd blocks can escape. " +
                "So the backward reading of an even word from a start rho in [0, 2] stays in Omega_w. For |w| = 1 the disc Omega_w meets the real axis exactly in [0, 2], so on the unit circle no real value above 2 is read; " +
                "inside the disc the open mapping theorem moves the largest real value read back to the circle. " +
                "For an algebraic integer lam in (0, 1) every embedding of Q(lam) into C carries the reading identity to a conjugate, so all conjugates of lam have modulus less than 1, and Kronecker's theorem excludes this.")),
            Paragraph(Text(
                "Literature. The open mapping theorem for analytic functions and Kronecker's theorem on algebraic integers all of whose conjugates lie in the closed unit disc are used from the pinned library. " +
                "The statements about this map family are derived in this repository. No source stating them was found; not finding a source does not show that none exists. " +
                "Related work: backward readings by Moebius maps are the subject of Moebius number systems (P. Kurka, A symbolic representation of the real Moebius group, Nonlinearity 21 (2008), 613-623), " +
                "and finiteness of beta-expansions forces arithmetic conditions on the base (C. Frougny and B. Solomyak, Finite beta-expansions, Ergodic Theory Dynam. Systems 12 (1992), 713-723; S. Akiyama, Cubic Pisot units with finite beta expansions, in Algebraic Number Theory and Diophantine Analysis, de Gruyter, 2000, 11-26). " +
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
                        "With d = 1 - w, v = 2 (1 + u) / (3 + u); the strict inequality is a real polynomial inequality in the real and imaginary parts of u and w after clearing |3 + u|^2, which is positive because u = -3 would give |-3 d - 2| <= 2 with Re d >= 0. " +
                        "The denominators do not vanish: u = -1 would give |d + 2| <= 2 with Re d >= 0 and d != 0, and 1 + 2 / (1 + u) = 0 means u = -3.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "w != 1: for w = 1 and u = -1 the disc condition reads 2 <= 2 and 1 + u = 0. " +
                        "|w| <= 1: for w = 2 and u = -1 the disc condition reads 1 <= 2 and 1 + u = 0.")),
                    Paragraph(Text(
                        "One central step is not enough (exact hand computation, not compiled): for w = i and u = 2i the start lies on the boundary, |u (1 - w) - 2| = 2; one inverse central step gives 2 / (1 + 2i) with |2 / (1 + 2i) (1 - i) - 2| = 6 sqrt 5 / 5, about 2.68, outside the disc, while two steps give 2 sqrt 13 / 13, about 0.55. " +
                        "For odd blocks one central step maps Omega_w into Omega_conj(w), the disc of the conjugate parameter, so the invariance argument does not carry over."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-back-ne"),
                DeclarationHandle.Create(Module + "back_ne_of_evenWord"),
                H("An even word reads a real value above 2 only at theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let l be an even word, rho, theta real with 0 <= rho <= 2, theta > 1 and back theta rho l > 2. Then no complex w with |w| <= 1 has back w rho l = back theta rho l. " +
                        "By induction on the word, |back w rho l (1 - w) - 2| <= 2 for |w| <= 1, w != 1, with non-vanishing denominators: the start gives |(rho - 2) - rho w| <= 2, a corner step multiplies u (1 - w) - 2 by w, and two central steps are the previous theorem. " +
                        "On the real axis, for parameters at least 1 all values are non-negative, and by induction back theta rho l >= back 1 rho l, with equality only when back theta rho l <= 2; so r = back theta rho l > 2 gives back 1 rho l < r. " +
                        "The reading is continuous on the closed unit disc and holomorphic inside it. If r were read, take the largest real value t0 >= r read on the closed disc, at w0. " +
                        "For |w0| < 1 the open mapping theorem gives a larger real value, or a constant reading, which contradicts back 1 rho l < r; w0 = 1 gives t0 < r; for |w0| = 1, w0 != 1 the squared disc condition reads 2 t0 (t0 - 2)(1 - Re w0) <= 0, impossible for t0 > 2.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "rho <= 2: for l = C Z Z C (corner, central, central, corner), rho = 10 and theta = 2 the reading is 142/25, and w = -23/50 reads the same value. " +
                        "0 <= rho: for the same word, rho = -10 and theta = 2 the reading is 98/15, and w = 17/30 reads the same value. " +
                        "theta > 1: for theta = 1 the parameter w = 1 reads the same value. " +
                        "back theta rho l > 2: for the empty word every w reads rho, and for l = C with rho = 0 every w reads 2. " +
                        "The word is even: for l = C Z C C C, rho = 2, theta = 1 / (2 - sqrt 2) and w = 1 / (2 + sqrt 2), about 0.293, both readings equal 28/13."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-rational"),
                DeclarationHandle.Create(Module + "evenWord_not_rational"),
                H("Even words never join two rationals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be an algebraic integer in (0, 1), l an even word and r, rho rationals with 0 <= rho <= 2 and r > 2. Then back (1 / lam) rho l != r. " +
                        "Ring homomorphisms commute with the backward reading, so every embedding tau of Q(lam) into C gives back (1 / tau(lam)) rho l = r. " +
                        "If |tau(lam)| >= 1, then w = 1 / tau(lam) lies in the closed unit disc, and the previous theorem with theta = 1 / lam > 1 excludes it. " +
                        "So every conjugate of the nonzero algebraic integer lam has modulus less than 1; Kronecker's theorem makes lam a root of unity, which contradicts 0 < lam < 1.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "Integrality: for lam = 1/2, l = C and rho = 1 the reading is 4. " +
                        "lam < 1: for lam = 1, l = C and rho = 1 the reading is 3. " +
                        "0 < lam: for lam = 1 - sqrt 2, l = C C and rho = 1 the reading is 3. " +
                        "The word is even: the example with reading 28/13 above, at lam = 2 - sqrt 2. " +
                        "rho <= 2: for the empty word and rho = r = 3. " +
                        "0 <= rho: for lam = (3 - sqrt 5) / 2, two corner steps and rho = -2/3 the reading is 8/3. " +
                        "r > 2: for the empty word and rho = r = 1. " +
                        "Whether rho <= 2 is needed for non-empty even words is not decided here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-even-odd-block"),
                DeclarationHandle.Create(Module + "odd_central_block"),
                H("A non-trivial address has an odd central block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam < 1 be an algebraic integer, q rational and n such that the orbit of q under mirrorStep lam reaches 1 or 2 after n steps, and q is not on the trivial list. " +
                        "Then there are a < c < n with c - a even, the points after a and after c steps above 2, and every point strictly between them at most 2: two consecutive corner steps separated by an odd number c - a - 1 of central steps. " +
                        "No sign of lam is assumed: for lam <= 0 the frozen classification mirrorStep_hits_iff of MirrorLineAddress gives only the trivial list, so lam > 0, and without any corner step the orbit is that of the multiplier 0. " +
                        "Let a be the first and e the last corner step. The point r after a steps is rational and above 2, and the point rho after e + 1 steps is rational with rho <= 2 and rho >= 0, since by the frozen iterate_nonpos a point at most 0 never reaches 1 or 2. " +
                        "The reading identity, which also holds in the branch where the division convention 2 / 0 = 0 is used, gives r = back (1 / lam) rho l for the word l of steps a to e. " +
                        "If every two adjacent corner steps had an odd index difference, every block of central steps would have even length and l would be an even word, which the previous theorem excludes.")),
                    Paragraph(Text(
                        "Each hypothesis is needed (exact hand computations, not compiled). " +
                        "Integrality: for lam = 1/2 and q = 4 one corner step reaches 1. " +
                        "lam < 1: for lam = 1 and q = 3 one corner step reaches 1. " +
                        "The parity condition is attained at its minimum: for lam = 2 - sqrt 2 the start 28/13 has corner steps at the indices 0, 2, 3 and 4, and the only pair is (a, c) = (0, 2).")),
                    Paragraph(Text(
                        "Consequence. Since a < c and c - a is even, c >= a + 2, and b = a + 1 is a central step between two corner steps: every non-trivial address has at least two corner blocks.")),
                    Paragraph(Text(
                        "Not claimed. The statement that every non-trivial address of an algebraic integer in (0, 1) forces a real conjugate greater than 1 remains open. " +
                        "This module shows that an address needs two consecutive corner steps separated by an odd number of central steps, which in particular gives at least two corner blocks. " +
                        "Floating-point readings, not proofs, show that the shapes j >= 2 corner steps, one central step, k corner steps and one corner step, three central steps, k corner steps have non-real roots of modulus at least 1 and no positive real root above lam, so a statement forcing a real conjugate greater than 1 does not transfer to them."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the disc inequality for two central steps and the reading comparison for even words carry the content; the rationality statement adds the transfer to embeddings and Kronecker's theorem, and the statement on addresses adds the reading identity, the choice of the corner steps and the parity argument.")))));
}
