using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorLargeConjugateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeConjugate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The union V of the closed discs of radius 5/12 about 11/12 and of radius 1 about 2 contains 1 and 2 and is mapped into itself by s -> tau * s + 2 for norm of tau at most 1/3 and by s -> 2 / (s + 1); along a mirror-line orbit that reaches 1 or 2 the absolute imaginary part of the conjugate image does not decrease, so a real multiplier lam with a non-real conjugate mu of norm at least 3 and at least 2 * lam gives the complete classification of the rational starts that reach 1 or 2, on the line and on the face.",
        H("Complete classification through a large non-real conjugate"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q has a finite address when its orbit reaches 1 or 2; the trivial list consists of q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2. " +
                "The frozen classification mirrorStep_hits_iff covers a real conjugate below -1, and the one-disc classification of the conjugate-disc module covers a conjugate in the closed left half-plane. " +
                "Both exclude the ray sigma(lam) x, x > 0, from an invariant set. When the conjugate lies in the open right half-plane the ray meets the invariant set, and a positive real conjugate can indeed fail: see the example under the third theorem. " +
                "This module gives a criterion with no condition on the argument of the conjugate: a non-real conjugate mu = sigma(lam) with |mu| >= 3 and |mu| >= 2 lam gives the complete classification. For 0 < lam < 1 the second condition follows from the first, since |mu| >= 3 > 2 > 2 lam.")),
            Paragraph(Text(
                "Mechanism. By the mechanism of the conjugate-disc module, a set U in C containing 1 and 2 and mapped into itself by h(s) = tau s + 2 with tau = 1 / mu and by c(s) = 2 / (s + 1) contains the image of every start of Q(lam) whose orbit reaches 1 or 2. " +
                "Here U = V, the union of the closed disc of radius 5/12 about 11/12 and the closed disc of radius 1 about 2. " +
                "Along an orbit that reaches 1 or 2 every point has its image in V, and on V the real part is at least 1/2. " +
                "A central step z -> 2 / z - 1 whose image has real part at least 1/2 starts from |z| <= 4/3 and multiplies the absolute imaginary part by at least 9/8. " +
                "A corner step z -> mu (z - 2) has imaginary part Re mu Im z + Im mu (Re z - 2); on V, |Re z - 2| <= 3/2, so with |Re mu| >= 3/2 and 3 |Im mu| <= |Im z| it does not decrease the absolute imaginary part. " +
                "Hence the absolute imaginary part of the image never decreases along such an orbit and the orbit cannot end at the real points 1 and 2.")),
            Paragraph(Text(
                "Literature. Blocking finite expansions through a conjugate is the classical device for beta-expansions, as recorded in the conjugate-disc module (Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12 (1980), 269-278). " +
                "No source stating the invariant set V, the monotonicity of the imaginary part along this mirror-line reading, or the resulting classification was found; not finding a source does not show that none exists. " +
                "The statements below are derived in this repository, and no claim of priority is made.")),
            Describe.Lean(
                DescribeId.Create("mirror-large-conjugate-invariant"),
                DeclarationHandle.Create(Module + "largeConj_invariant"),
                H("The invariant set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex with |tau| <= 1/3 and let V be the union of the closed disc of radius 5/12 about 11/12 and the closed disc of radius 1 about 2. " +
                        "Then 1 and 2 lie in V, V is mapped into itself by s -> tau s + 2 and by s -> 2 / (s + 1), and every s in V has 1/2 <= Re s <= 3, |Im s| <= 1 and |s| <= 3. " +
                        "Since |s| <= 3 on V, |tau s| <= 1 and tau s + 2 lies in the disc about 2. " +
                        "The map c sends the disc about 2 onto the disc with diameter [1/2, 1] and the disc about 11/12 onto the disc with diameter [6/7, 4/3]; both lie in the disc with diameter [1/2, 4/3], which is the disc about 11/12. " +
                        "In coordinates, w = s + 1 satisfies |w - 11/4| <= 5/4 on V, which is the preimage of the disc about 11/12 under w -> 2 / w.")),
                    Paragraph(Text(
                        "The bound |tau| <= 1/3 is sharp for this set: for every real tau > 1/3 the point 3 of V is sent to 3 tau + 2 > 3, outside V. " +
                        "The bounds on V are attained: Re s = 1/2 and Re s = 3 at the real points 1/2 and 3, |Im s| = 1 at 2 + i, and |s| = 3 at 3."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-large-conjugate-imaginary"),
                DeclarationHandle.Create(Module + "iterate_ne_of_im_le"),
                H("The imaginary part along an orbit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma : Q(lam) -> C a ring homomorphism with mu = sigma(lam), |mu| >= 3 and |Re mu| >= 3/2. " +
                        "Let t in Q(lam) have Im sigma(t) != 0 and 3 |Im mu| <= |Im sigma(t)|. Then for every n, (mirrorStep lam)^n(t) != 1 and != 2. " +
                        "The proof is induction on n for an arbitrary start: if the orbit of t reaches 1 or 2 after n + 1 steps, the mechanism places sigma(t) and the image of the next point t' in V, the step estimates above give |Im sigma(t)| <= |Im sigma(t')|, and the induction hypothesis applies to t'. " +
                        "At n = 0 the start would be 1 or 2, whose image is real.")),
                    Paragraph(Text(
                        "The hypothesis |Re mu| >= 3/2 replaces |Im mu| <= 1/3 of the preregistered statement; together with |mu| >= 3 the latter implies the former, so the stated form is more general. " +
                        "Im sigma(t) != 0 is needed: for lam = 3, sigma the inclusion of Q(3) = Q in C and t = 1, every other hypothesis holds (mu = 3 is real, so 3 |Im mu| = 0), and the orbit is 1 at n = 0. " +
                        "For the remaining hypotheses, |mu| >= 3 (through |tau| <= 1/3, the invariance of V), |Re mu| >= 3/2 and 3 |Im mu| <= |Im sigma(t)| (the corner estimate), no example is known in which dropping one of them makes the conclusion fail; they are the hypotheses the estimates use."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-large-conjugate-ray"),
                DeclarationHandle.Create(Module + "iterate_lam_mul_ne"),
                H("Positive rational multiples of the multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma : Q(lam) -> C with mu = sigma(lam) not real, |mu| >= 3 and 2 lam <= |mu|. " +
                        "Then for every rational x > 0 and every n, (mirrorStep lam)^n(lam x) != 1 and != 2. " +
                        "If lam <= 0 the start lam x is non-positive and the orbit stays non-positive. Let lam > 0 and suppose the orbit of lam x reaches 1 or 2. " +
                        "The image mu x of the start is not real, so the hit is not at n = 0, and mu x lies in V, so |mu| x <= 3 and lam x <= |mu| x / 2 <= 3/2: the first step is central. " +
                        "Its image 2 / (mu x) - 1 lies in V, so by the central estimate |mu| x <= 4/3, hence lam x <= 2/3 and the next point 2 / (lam x) - 1 is at least 2; its image is not real, so it is not 2, and the second step is a corner step. " +
                        "Its image is mu (2 / (mu x) - 3) = 2 / x - 3 mu, of imaginary part -3 Im mu. Membership in V gives 3 |Im mu| <= 1, hence |Re mu| >= 3/2 because |mu| >= 3, and the previous theorem applies to this point.")),
                    Paragraph(Text(
                        "The preregistered statement asks 2 lam < |mu|; the non-strict form proved here is stronger. " +
                        "Im mu != 0 is needed: for lam = 2 - sqrt 2 the conjugate 2 + sqrt 2 is real, at least 3 and at least 2 lam, and the rational start 28/13 reaches 2 in five steps, 28/13 -> (2/13) lam -> 12 + (13/2) sqrt 2 -> 7 + 3 sqrt 2 -> 4 + sqrt 2 -> 2. " +
                        "The orbit of 28/13 is compile-checked as an example in the module. The embedding of Q(2 - sqrt 2) into C that sends 2 - sqrt 2 to 2 + sqrt 2, and the fact that 28/13 is not on the trivial list, are compile-checked in the shared file of the registrations of this module. " +
                        "The point 28/13 is a rational start; the positive rational multiple of lam on its orbit is (2/13) lam, which reaches 2 in four steps.")),
                    Paragraph(Text(
                        "|mu| >= 3 cannot be replaced by |mu| > 1 while the other hypotheses are kept. The polynomial 54 x^5 + 63 x^4 + 96 x^3 + 52 x^2 + 22 x - 4 is irreducible over Q and has a real root lam, about 0.130737, in (0, 1). " +
                        "Its other roots are two pairs of non-real conjugates, about -0.17704 +- 1.03221 i of modulus about 1.04729 and about -0.47166 +- 0.54232 i of modulus about 0.71873. " +
                        "With mu the first pair, Im mu != 0 and 2 lam, about 0.26147, is at most |mu|, so every hypothesis except |mu| >= 3 holds. " +
                        "The rational start 14/5 is not on the trivial list, since 4 (-2)^k (14/5 - 1) = 14/5 + 2 would give (-2)^k = 2/3, and it reaches 2 at step eleven, through the steps corner, central, corner, corner, central, corner, corner, corner, central, corner, corner " +
                        "(points about 2.8, 0.10459, 18.1223, 2.10779, 0.014092, 140.925, 18.1626, 2.11306, 0.014781, 134.310, 17.2979, 2). The first step is a corner step, so the positive rational multiple (4/5) lam of lam reaches 2 in ten steps. " +
                        "This example was checked in exact arithmetic in Q[x] / (f) and is not compile-checked. " +
                        "The constant 3 is not optimal for the method: the same argument with two other discs reaches about 2.261, (5 - sqrt 2) / (3 - sqrt 2), where the central factor drops to 1; the optimal constant for the statement is not known.")),
                    Paragraph(Text(
                        "2 lam <= |mu| is used to force the first two steps to be central and then corner. Whether the statement holds without it, which concerns lam >= |mu| / 2 >= 3/2 and lies outside the subdivision range 0 < lam < 1, is not known. A search over all words of at most nine backward steps from 1 or 2 and all rational starts a / b with b at most 8 and a at most 6 b found no example with a non-real conjugate of modulus at least 3 and 2 lam > |mu|; this is not a proof."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-large-conjugate-classification"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_large"),
                H("Complete classification on the mirror line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the hypotheses of the previous theorem, a rational q reaches 1 or 2 under mirrorStep lam if and only if q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural number k. " +
                    "This is the abstract classification of the conjugate-disc module, which states the complete classification exactly when no positive rational multiple of lam reaches 1 or 2, applied with the previous theorem. " +
                    "The hypotheses are those of the previous theorem, and the example 28/13 for lam = 2 - sqrt 2 shows that Im mu != 0 is needed here as well."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-large-conjugate-face"),
                DeclarationHandle.Create(Module + "face_hits_iff_of_large"),
                H("The face form of the classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let lam > 0 and sigma : Q(lam) -> C with mu = sigma(lam) not real, |mu| >= 3 and 2 lam <= |mu|. For reals a, b > 0 with rational ratio and P one of (a, b, b), (b, a, b), (b, b, a), " +
                    "the face reading faceStep (1 / lam) started at P reaches a vertex or the centre if and only if a = b or 4 (-2)^k (a - b) = a + 2 b for some natural number k. " +
                    "The shape is that of the frozen face_hits_iff, with the real conjugate below -1 replaced by a non-real conjugate of modulus at least 3 and at least 2 lam. " +
                    "It is face_hits_iff_of_mirror_hits_iff of the mirror-line module applied with the classification above at q = a / b. " +
                    "For 0 < lam < 1, the range of the subdivision problem, 2 lam <= |mu| follows from |mu| >= 3 (indeed |mu| >= 2 suffices), so there the hypotheses reduce to a non-real conjugate of modulus at least 3. " +
                    "lam > 0 is the hypothesis of the face reduction face_hits_iff_of_mirror_hits_iff that is used. The example lam = -3 of the conjugate-disc module shows that this reduction fails for negative lam in general, but its conjugate -3 is real and does not meet the hypotheses of this theorem; whether lam > 0 can be dropped in this statement is not known."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the content is in the invariant set, the monotonicity of the imaginary part and the exclusion of the ray; " +
                "the classification on the mirror line is the abstract classification of the conjugate-disc module with the exclusion of the ray, and the face form is the face reduction of the mirror-line module with that classification.")))));
}
