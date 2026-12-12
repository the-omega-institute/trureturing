using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorFirstReturnDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorFirstReturn.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pairing a point of Q(lam) with its image under an embedding sigma of Q(lam) into a field L, with y = sigma(lam), and moving both by the mirror-line step whose branch is chosen by the real coordinate, a hitting orbit keeps the second coordinate in every set U that contains 1 and 2 and is mapped into itself by h s = s / y + 2 and by c s = 2 / (s + 1), until it hits; so if, for every positive rational x, some step of the paired orbit of (lam x, y x) that is not preceded by the pair (2, 2) has its second coordinate outside U, the rational starts that reach 1 or 2 are exactly those of the trivial list; for L = C and U in the closed right half-plane it suffices that at some such step, if and when the real coordinate under the corner steps first returns to a value at most 2, the second coordinate, moved by as many corner steps s -> y (s - 2), lies outside the closed unit disc about 1.",
        H("Looking ahead along the real orbit: paired steps and a first-return criterion"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k. " +
                "Let sigma be an embedding of Q(lam) into a field L, g the generator lam of Q(lam) and y = sigma(g). " +
                "An invariant set is a set U of L that contains 1 and 2 and is mapped into itself by h s = s / y + 2 and by c s = 2 / (s + 1). " +
                "The frozen mirrorStep_iterate_ne_of_not_mem of MirrorConjugateDisc says that a point t of Q(lam) whose orbit reaches 1 or 2 has sigma t in every invariant set; the frozen mirrorStep_hits_iff_of_ray turns this into a criterion on the ray {y x : x > 0}.")),
            Paragraph(Text(
                "The idea. The orbit of a point of Q(lam) stays in Q(lam), so the real point and its image under sigma can be moved together: the pair (t, z) goes to (lam (t - 2), y (z - 2)) when t > 2 and to (2 / t - 1, 2 / z - 1) otherwise, the branch being chosen by the real coordinate. " +
                "Along a hitting orbit, every later point also hits, so the second coordinate stays inside every invariant set until the hit. " +
                "An invariant set can therefore be tested at any step of the paired orbit, not only at the start. " +
                "This matters because the invariant sets that can be written down, such as unions of discs or cones, are coarse: they may contain the conjugate of a point while a later conjugate of the same orbit already lies outside.")),
            Paragraph(Text(
                "Literature. Using the itinerary of a point under one embedding to constrain its image under another embedding is a common idea for piecewise maps. " +
                "No source stating this criterion for this family of maps was found; not finding a source does not show that none exists. " +
                "The statements are derived in this repository. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-first-return-pair-step"),
                DeclarationHandle.Create(Module + "pairStep"),
                H("The paired step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "pairStep lam y (t, z) is (lam (t - 2), y (z - 2)) when 2 < t and (2 / t - 1, 2 / z - 1) otherwise. " +
                        "Its first coordinate follows mirrorStep lam; the second follows the same formula with lam replaced by y. " +
                        "For t in Q(lam), the paired orbit of (t, sigma t) stays of the form (t', sigma t') with t' in Q(lam), and t' is the corresponding point of the mirror-line orbit of t: a corner step gives g (t' - 2) and a central step gives 2 / t' - 1, and in Lean the division by 0 gives 0 on both sides. " +
                        "This pairing is a private lemma of the module."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-first-return-lookahead"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_ne_of_pairStep_not_mem"),
                H("The lookahead lemma"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let U be an invariant set, t0 a point of Q(lam) and n a natural number. Suppose that none of the first n pairs of the paired orbit of (t0, sigma t0) is (2, 2), and that the second coordinate of the n-th pair is not in U. Then the orbit of t0 under mirrorStep lam never reaches 1 or 2. " +
                        "Nothing is assumed about lam or about the field L.")),
                    Paragraph(Text(
                        "Proof. Suppose the orbit reaches 1 or 2 at step N. If N >= n, the n-th pair is (t', sigma t') and the orbit of t' reaches 1 or 2 after N - n steps, so sigma t' is in U by the frozen lemma, against the hypothesis. " +
                        "If N < n, the N-th pair has real coordinate 1 or 2, so it is (1, 1) or (2, 2). The pair (2, 2) is excluded by hypothesis. The pair (1, 1) is fixed by the paired step, since 2 / 1 - 1 = 1, so the n-th pair is (1, 1) and its second coordinate 1 is in U, against the hypothesis.")),
                    Paragraph(Text(
                        "Relation to the frozen statements. With n = 0 the hypothesis on the earlier pairs is empty and the lemma is the frozen mirrorStep_iterate_ne_of_not_mem. " +
                        "The pair (1, 1) need not be excluded in the hypothesis: after it the second coordinate is constantly 1, which lies in U.")),
                    Paragraph(Text(
                        "Necessity. The hypothesis on the earlier pairs cannot be dropped: for lam = 1/2, L = ULift R (the real numbers lifted to an arbitrary universe), sigma the inclusion, U the positive reals (it contains 1 and 2 and is mapped into itself by h s = 2 s + 2 and by c), t0 = 2 and n = 1, the first pair is (0, 0) and 0 is not in U, while t0 = 2 is itself a hit. " +
                        "This example is compiled in the registration of this lemma.")),
                    Paragraph(Text(
                        "What n >= 1 adds over n = 0 for the same U (hand derivation, not compiled). Take lam = 2 - sqrt 2, L = R, sigma with sigma(sqrt 2) = -sqrt 2, U the positive reals and t0 = lam. " +
                        "Then sigma t0 = 2 + sqrt 2 is in U, so the case n = 0 gives nothing for this U; the first pair is (1 + sqrt 2, 1 - sqrt 2), and 1 - sqrt 2 is not in U, so the case n = 1 shows that the orbit of t0 never reaches 1 or 2.")),
                    Paragraph(Text(
                        "Lookahead does not go beyond the least invariant set (hand derivation, not compiled). For lam > 0 every hitting point is positive, and the two backward branches from a hitting point are compatible on the real coordinate, so the images under sigma of the hitting points of Q(lam) form exactly the least invariant set M: t hits if and only if sigma t is in M. " +
                        "M can rarely be written down. What lookahead does is let a larger, constructible U, such as a union of discs or a cone, be checked a few steps further along the real orbit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-first-return-lookahead-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_pairStep"),
                H("The lookahead criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let U be an invariant set. Suppose that for every positive rational x there is a natural n such that none of the first n pairs of the paired orbit of (lam x, y x) is (2, 2) and the second coordinate of the n-th pair is not in U. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list.")),
                    Paragraph(Text(
                        "Proof. By the frozen mirrorStep_hits_iff_forall_iff it suffices that no orbit of lam x with x a positive rational reaches 1 or 2. The point g x of Q(lam) has real value lam x and image y x, so the lookahead lemma applies to t0 = g x. " +
                        "With n = 0 for every x the hypothesis is the ray condition, and the criterion is the frozen mirrorStep_hits_iff_of_ray."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-first-return-outside"),
                DeclarationHandle.Create(Module + "FirstReturnOutside"),
                H("Outside the unit disc at the first return"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "FirstReturnOutside lam y (t, z) says: whenever t takes exactly j corner steps u -> lam (u - 2) before it is first at most 2, the point z moved by the same number of steps s -> y (s - 2) is outside the closed disc of radius 1 about 1. " +
                        "The condition is stated at the return point; it needs no inverse of y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-first-return-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_firstReturn"),
                H("The first-return criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let L = C and U an invariant set in the closed right half-plane. Suppose that for every positive rational x there is a natural n such that none of the first n pairs of the paired orbit of (lam x, y x) is (2, 2) and the n-th pair satisfies FirstReturnOutside. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list.")),
                    Paragraph(Text(
                        "Proof. As before it suffices that no orbit of lam x reaches 1 or 2. Suppose the orbit of lam x reaches 1 or 2 at step N, and take the n given by the hypothesis. " +
                        "If N < n, the N-th pair is (1, 1), as (2, 2) is excluded, so the n-th pair is (1, 1), and FirstReturnOutside at j = 0 would ask for 1 < |1 - 1|. " +
                        "If N >= n, the n-th pair is (t', sigma t') and the orbit of t' hits. If the real orbit of t' never comes down to at most 2 it consists of corner steps, all above 2, and does not hit. Otherwise take the least such j and u = F^j(t') with F v = g (v - 2). Then u has real value at most 2, sigma u = G^j(sigma t') with G s = y (s - 2) (this needs no y != 0), and the hypothesis gives |sigma u - 1| > 1. " +
                        "The values before step j are above 2, so the hit is at step j or later. At step j, u is 1 or 2, so sigma u is 1 or 2 and |sigma u - 1| <= 1, a contradiction. Later, the orbit of the next point v = 2 / u - 1 hits, so sigma v = 2 / sigma u - 1 lies in U by the frozen lemma and has nonnegative real part. " +
                        "But for w = sigma u, |w - 1| > 1 is 2 Re w < |w|^2, which is Re (2 / w - 1) < 0: the central step sends the outside of the closed unit disc about 1 into the open left half-plane. This is the contradiction.")),
                    Paragraph(Text(
                        "Relation to the frozen statements (hand derivation, not compiled). C implies the frozen mirrorStep_hits_iff_of_oneDisc of MirrorConjugateDisc: take U the union of discs given by the frozen oneDisc_invariant. " +
                        "If y != 0, use n = 0: Re (y x) <= 0 and y x != 0, so y x lies outside U, hence outside every disc of radius |y^-1|^j about h^j(1); since |G^j(z) - 1| = |y|^j |z - h^j(1)| with G s = y (s - 2), this is the condition 1 < |G^j(y x) - 1| at every j. " +
                        "If y = 0, that is lam = 0, use n = 1: the pair (0, 0) goes to (-1, -1), where the condition at j = 0 reads |-1 - 1| = 2 > 1, and the premise of the condition fails for j >= 1.")),
                    Paragraph(Text(
                        "Necessity, pointwise (hand derivation, not compiled). Take lam = 2 - sqrt 2, the embedding with sigma(sqrt 2) = -sqrt 2 and x = 2/13. " +
                        "The strict inequality in FirstReturnOutside cannot be relaxed at a single step: with n = 1 the first pair is (12 + (13/2) sqrt 2, 12 - (13/2) sqrt 2); it takes three corner steps before its first return, and the return pair is (2, 2), at distance exactly 1 from 1. So the relaxed condition holds at this x, while the orbit of lam x reaches 2. " +
                        "The hypothesis on the earlier pairs cannot be dropped at a single step: with n = 6 the fourth pair is (2, 2), the fifth (0, 0) and the sixth (-1, -1), and FirstReturnOutside holds at (-1, -1) with j = 0, since |-1 - 1| = 2. " +
                        "The orbit of 28/13, whose second point is lam x, is compiled in the registrations of MirrorLargeConjugate; the paired computations above are not compiled. " +
                        "Whether the whole criterion survives either relaxation is not known.")),
                    Paragraph(Text(
                        "Not known, and not part of this module. The hypothesis that U lies in the closed right half-plane is used in the proof; whether it can be relaxed is not known. The lookahead criterion does not need it. " +
                        "For given lam and y the hypothesis is a condition on all positive rationals x; turning it into an explicit region in lam and y is not part of this module."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the lookahead lemma carries the pairing of the two orbits and the fixed pair (1, 1); the lookahead criterion applies it to the paired starts (lam x, y x); the first-return criterion carries the least first return, the pull-back of the corner steps to the return point and the half-plane estimate for the central step.")))));
}
