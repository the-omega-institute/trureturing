using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorConeCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorConeCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The central step s -> 2 / (s + 1) maps the part of the closed right half-plane inside the open wedge of slope kappa with apex -1 into the closed disc of radius 1 about 1 cut by the open cone of slope kappa at the origin; a set S that contains the image of the cut disc under s -> s / y + 2, is mapped into itself, lies in the wedge and in the closed right half-plane and avoids the ray through the conjugate y, with kappa * Re y at most |Im y|, gives the complete classification of the rational starts that reach 1 or 2; a rectangle in the closed lower half-plane supplies such an S for every non-real conjugate y with Re y > 0 and |y|^2 - Re y at least 3/2.",
        H("Complete classification through a cone criterion and a conjugate in the right half-plane"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these are the rational starts that reach 1 or 2 for every multiplier. " +
                "For an embedding sigma of Q(lam) into C write y = sigma(lam). The frozen mirrorStep_hits_iff_of_ray of MirrorConjugateDisc reduces the classification to a set U of complex numbers that contains 1 and 2, is mapped into itself by h(s) = s / y + 2 and by c(s) = 2 / (s + 1), and contains no point y x with x a positive rational. " +
                "On the closed right half-plane the image of c is the closed disc D1 of radius 1 about 1. For Re y > 0 the ray through y meets D1 near the origin, so U cannot contain all of D1.")),
            Paragraph(Text(
                "The criterion in words. Fix a slope kappa > 0. The open cone at the origin is |Im s| < kappa Re s, and the cut disc T is D1 intersected with this cone. " +
                "The wedge with apex -1 is |Im s| < kappa (1 + Re s). The central step maps the part of the closed right half-plane inside the wedge into T: c(s) - 1 = (1 - s) / (1 + s) has modulus at most 1 exactly when Re s >= 0, and c(s) = 2 conj(1 + s) / |1 + s|^2 gives |Im c(s)| / Re c(s) = |Im s| / (1 + Re s). " +
                "So it suffices to find a set S that contains h(T), is mapped into itself by h, lies in the closed right half-plane and in the wedge, and avoids the ray; then U = S union T works. " +
                "The cut disc contains 1 and 2, is mapped by c into itself since its points have Re s > 0 and |Im s| < kappa Re s < kappa (1 + Re s), and avoids the ray when kappa Re y <= |Im y|.")),
            Paragraph(Text(
                "Literature. Invariant sets for a contracting affine map together with a Moebius map are a standard device in the study of iterated function systems and of beta-expansions. " +
                "No source stating this criterion or the constant 3/2 of the right half-plane statement was found; not finding a source does not show that none exists. " +
                "The statements are derived in this repository. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-cone-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_cone"),
                H("The cone criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma an embedding of Q(lam) into C with y = sigma(lam), kappa > 0 and S a set of complex numbers such that: s / y + 2 lies in S for every s with |s - 1| <= 1 and |Im s| < kappa Re s; S is mapped into itself by s -> s / y + 2; every point of S has Re s >= 0 and |Im s| < kappa (1 + Re s); S contains no point y x with x a positive rational; and kappa Re y <= |Im y|. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "No condition on lam is needed; for every real lam the field Q(lam) has embeddings into C. " +
                        "The wedge is open and the condition on the ray is not strict, so the ray may lie on the boundary of the cone.")),
                    Paragraph(Text(
                        "Necessity. The hypothesis 0 < kappa cannot be dropped: for lam = (1 + sqrt 5) / 2 the start 4 goes to 2 lam = 1 + sqrt 5 and then to 2, and 4 is not on the trivial list; with kappa = 0 and S empty every other hypothesis holds for any embedding, since the cone and the wedge are empty and 0 <= |Im y|. " +
                        "This example is compiled in the registration of this theorem. " +
                        "The hypothesis on the cut disc cannot be dropped: in the same example take kappa = 1, S empty and the embedding with y = (1 - sqrt 5) / 2, so that kappa Re y <= 0 = |Im y| (hand computation, not compiled). " +
                        "For kappa > 0 the condition kappa Re y <= |Im y| holds exactly when no point y x with x a positive rational lies in the cut disc (hand derivation): if Re y > 0 and |Im y| < kappa Re y, the points y x with 0 < x <= 2 Re y / |y|^2 lie in the cut disc; if kappa Re y <= |Im y|, no point y x with x > 0 lies in the open cone. So this hypothesis is the weakest one that keeps the ray out of the cut disc. " +
                        "The other hypotheses are each used in the proof; no example is known in which only one of them fails and the conclusion fails, since such an example needs a multiplier with a non-trivial address and a non-real or negative conjugate meeting the remaining conditions. They are not claimed to be necessary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-cone-right"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_right"),
                H("A non-real conjugate in the right half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma an embedding of Q(lam) into C with y = sigma(lam), Re y > 0, Im y != 0 and 3/2 <= |y|^2 - Re y. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "Since |y - 1/2|^2 = |y|^2 - Re y + 1/4, the condition 3/2 <= |y|^2 - Re y says that y lies outside the open disc of radius sqrt 7 / 2, about 1.3229, about 1/2.")),
                    Paragraph(Text(
                        "Proof. Write y = a + b i with a > 0, N = a^2 + b^2 and m = N - a >= 3/2. If b < 0, replace sigma by its composition with complex conjugation: this replaces y by its conjugate, keeps Re y and |y|, and the conclusion does not mention sigma. So let b > 0. " +
                        "Take kappa = b / a, U = max(2N / m, 2 + (2a + b) / N), I = max(b U / m, min(4b, 2b + a) / N) and the rectangle S of the points w with 0 <= Re w <= U, -I <= Im w <= 0 and -Im w < kappa (1 + Re w), which lies in the closed lower half-plane. " +
                        "For s = u + v i the point h(s) has real part 2 + (a u + b v) / N and imaginary part (a v - b u) / N, and kappa (1 + Re h(s)) + Im h(s) = (3 Im y + Im s) / Re y. " +
                        "So for h(s) in the closed lower half-plane the wedge condition for h(s) is Im s > -3 Im y; the upper half of the wedge condition holds there automatically.")),
                    Paragraph(Text(
                        "The hypotheses of the cone criterion. The cut disc: for |s - 1| <= 1 and |v| < kappa u one has 0 < u <= 2, |v| <= 1 and a |v| < b u, so Im h(s) < 0, b u - a v is below 4b and at most 2b + a, and a u + b v lies between -b and 2a + b; v > -3b follows from v > -kappa u >= -2b / a when a >= 2/3 and from v >= -1 and b^2 >= 3/2 when a < 2/3. " +
                        "The rectangle: for s in S, Im h(s) <= 0 uses a > 0, Im h(s) >= -I uses b U <= I m, Re h(s) <= U uses U m >= 2N, Re h(s) >= 0 uses b I <= 2N, and v >= -I > -3b uses I < 3b. " +
                        "The ray: y x for x > 0 has imaginary part b x > 0, while S lies in the closed lower half-plane. The condition kappa Re y <= |Im y| is an equality. " +
                        "The numerical facts: b <= m; I < 3b reduces to U < 3m, where 2N / m < 3m follows from m >= 3/2 and a^2 - a <= m; the tightest part of b I <= 2N is b^2 (2N + 2a + b) <= 2 N^2 m, proved with b <= (2/5) b^2 + 5/8 and a polynomial inequality in a and m - 3/2.")),
                    Paragraph(Text(
                        "Necessity. The hypothesis Im y != 0 cannot be dropped: for lam = 2 - sqrt 2 the embedding with y = 2 + sqrt 2 has Re y > 0 and |y|^2 - Re y = 4 + 3 sqrt 2 >= 3/2, and the start 28/13 reaches 2 in five steps while it is not on the trivial list. " +
                        "This example is compiled in the registration of this theorem. " +
                        "The hypothesis 0 < Re y is used in the proof twice, for the invariance of the closed lower half-plane under h and for kappa = Im y / Re y. It is not claimed to be necessary: for Re y = 0 the conclusion also follows from the cone criterion with another slope and another rectangle (hand derivation, not a declaration of this module), and for Re y < 0 this construction is not available. " +
                        "The constant 3/2 is used in the proof and is not known to be necessary. Floating-point readings, not proofs: with these U and I, on a grid of step 0.004 in Re y and Im y up to 6.4, the construction fails at some point for every lower bound on |y|^2 - Re y up to 1.48 (the last failures are near Re y = 1.81 with Im y about 0.1) and at no point for the bound 3/2. " +
                        "A limit of the cone criterion itself (hand derivation, not compiled): for Re y > 0, Im y != 0 and |y - 1|^2 < 2/3 no set S and slope kappa satisfy its hypotheses. The set S is not empty and contains the orbit under h of each of its points; the closed convex hull of such an orbit contains the fixed point p = 2 / (1 - 1/y) of h (the orbit converges to p when |y| > 1, and turns around p by the angle -arg y at each step when |y| <= 1); the closed wedge |Im s| <= kappa (1 + Re s) and the closed right half-plane are convex, so p lies in both. With |Im p| = 2 |Im y| / |y - 1|^2, 1 + Re p = 3 + 2 (Re y - 1) / |y - 1|^2, which is at least 1 because Re p >= 0, and kappa <= |Im y| / Re y this gives |y - 1|^2 >= 2/3. " +
                        "Near the real axis the excluded region |y - 1|^2 < 2/3 is Re y < 1 + sqrt(2/3), about 1.8165, while 3/2 <= |y|^2 - Re y on the real axis is Re y >= (1 + sqrt 7) / 2, about 1.8229.")),
                    Paragraph(Text(
                        "Comparison with mirrorStep_hits_iff_of_large of MirrorLargeConjugate, which asks for a non-real conjugate with |y| >= 3 and |y| >= 2 lam. " +
                        "For Re y > 0 and |y| >= 3 one has |y|^2 - Re y >= |y| (|y| - 1) >= 6, so in the right half-plane the present statement covers the region of that theorem without the condition |y| >= 2 lam, and adds non-real conjugates of modulus below 3, for example y = 1 + 2i, and conjugates with arbitrarily small imaginary part, for example y = 2 + i / 100.")),
                    Paragraph(Text(
                        "Reading on the face. This is a consequence, not a separate declaration: for 0 < lam, the cone criterion or this theorem plugged into the frozen face_hits_iff_of_mirror_hits_iff of MirrorLineAddress gives, for a, b > 0 with a / b rational and P one of (a, b, b), (b, a, b), (b, b, a), that the orbit of P under faceStep (1 / lam) reaches a vertex or the centre if and only if a = b or 4 (-2)^k (a - b) = a + 2b for some natural k."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the cone criterion carries the cone lemma for the central step and the choice U = S union T; the right half-plane statement carries the rectangle, the identity for the wedge condition and the polynomial inequalities for its constants.")))));
}
