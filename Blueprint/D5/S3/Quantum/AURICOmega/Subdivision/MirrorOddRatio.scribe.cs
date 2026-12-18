using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorOddRatioDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every real multiplier lam and every real start t, if the orbit of t under the mirror-line reading reaches 1 or 2, then with mu = lam^(-1) the start is u_k = h^k(1) for some k, where h(s) = mu s + 2, or there are integer polynomials P, Q with odd constant terms such that t Q(mu) = 2 P(mu); the proof is an induction on the number of steps that pulls the multiplicative invariant back along the orbit with the polynomial pairs (X P + Q, Q) for the corner step, (Q, Q + 2 P) for the central step and (1, W_k + 1) for a central step onto some u_k with k >= 1, and excludes the degenerate cases lam = 0 and t = 0 because a successor at most 0 never reaches 1 or 2.",
        H("Odd ratio along the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "Write mu = lam^(-1), with the convention mu = 0 for lam = 0, h(s) = mu s + 2 and u_k = h^k(1), so u_0 = 1, u_1 = mu + 2, u_2 = mu^2 + 2 mu + 2. " +
                "Say that a real number s satisfies Inv(s) when there are integer polynomials P, Q with odd constant terms P(0), Q(0) such that s Q(mu) = 2 P(mu). " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that classify the starts reaching 1 or 2 carry a hypothesis on the multiplier, such as lam <= 0 or a conjugate of lam in a prescribed region, and conclude that only the trivial list reaches; other frozen results show that the trivial list is incomplete for certain families of multipliers; the remaining frozen tools take a given invariant set or another orbit as input. " +
                "None of them gives a necessary condition that holds for every multiplier and restricts the start directly. " +
                "For lam = 1/2 the start 6 goes to 2 in one step and 6 is not on the trivial list, so the criteria whose conclusion is the trivial list do not apply there. " +
                "This module gives such a necessary condition, without any hypothesis on lam or t.")),
            Describe.Lean(
                DescribeId.Create("mirror-odd-ratio-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_imp_iterate_or_odd_ratio"),
                H("Odd-ratio necessary condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam and t be real. If the orbit of t under mirrorStep lam reaches 1 or 2, then t = u_k for some natural k, or Inv(t) holds: t Q(mu) = 2 P(mu) for integer polynomials P, Q with odd constant terms. " +
                        "The two degenerate cases are included. For lam = 0 the convention gives mu = 0, so u_0 = 1, u_k = 2 for k >= 1, and Inv(t) reads t Q(0) = 2 P(0). " +
                        "For t = 0 the reading gives 2 / 0 - 1 = -1. " +
                        "Both cases are covered by the compiled proof; a start t <= 0 never reaches 1 or 2, so for t = 0 the statement holds vacuously.")),
                    Paragraph(Text(
                        "Proof. Induction on the number n of steps, for all starts at once; write S(t) for the conclusion. " +
                        "For n = 0 the start is 1 = u_0, or 2, where P = Q = 1 gives 2 * 1 = 2 * 1. " +
                        "For n + 1 let t1 = mirrorStep lam t, which reaches 1 or 2 in n steps, so S(t1) holds by induction. " +
                        "If t1 <= 0, the frozen lemma iterate_nonpos of MirrorLineAddress keeps the whole orbit of t1 at most 0, so it reaches neither 1 nor 2; hence t1 > 0. " +
                        "Corner step, t > 2: t1 = lam (t - 2) > 0 forces lam != 0, so t = mu t1 + 2 = h(t1). If t1 = u_k then t = u_(k+1). If t1 Q(mu) = 2 P(mu) then t Q(mu) = mu t1 Q(mu) + 2 Q(mu) = 2 (X P + Q)(mu), and X P + Q has the odd constant term Q(0): the pair (X P + Q, Q). " +
                        "Central step, t <= 2: t1 = 2 / t - 1 > 0 forces t != 0, so t (t1 + 1) = 2. If t1 = u_0 = 1 then t = 1 = u_0. " +
                        "If t1 = u_k with k >= 1, then with W_0 = 1 and W_(k+1) = X W_k + 2, which satisfy W_k(mu) = u_k, the polynomial W_k + 1 has constant term 3 and t (W_k + 1)(mu) = 2 * 1: the pair (1, W_k + 1). " +
                        "If t1 Q(mu) = 2 P(mu) then t (Q + 2 P)(mu) = t Q(mu) + t t1 Q(mu) = t (1 + t1) Q(mu) = 2 Q(mu), and Q + 2 P has an odd constant term: the pair (Q, Q + 2 P). " +
                        "The invariant is written multiplicatively, t Q(mu) = 2 P(mu), so no step divides by Q(mu); this is why no hypothesis on lam or on Q(mu) != 0 is needed.")),
                    Paragraph(Text(
                        "The degenerate steps are excluded in the compiled proof by t1 > 0: lam = 0 in the corner step gives t1 = 0, and t = 0 in the central step gives t1 = -1. " +
                        "The conclusion is nevertheless closed under these preimages too (hand derivation, not needed by the compiled proof). " +
                        "For lam = 0 the point 0 satisfies neither branch, since u_0 = 1, u_k = 2 for k >= 1, and 0 = 2 P(0) contradicts P(0) odd, so the corner step from t1 = 0 never applies. " +
                        "At t = 0 with t1 = -1: -1 = u_0 is impossible; if -1 = u_k with k >= 1 then (W_k + 1)(mu) = 0 and the pair (W_k + 1, 1) gives 0 * 1 = 2 * 0; if -Q(mu) = 2 P(mu) then (Q + 2 P)(mu) = 0 and the pair (Q + 2 P, 1) gives Inv(0).")),
                    Paragraph(Text(
                        "Necessity and limits. " +
                        "The first branch cannot be dropped: for lam = 1/2, so mu = 2, the start 4 goes to 1 in one step, 4 = u_1, and Inv(4) fails because 4 Q(2) is 4 times an odd number while 2 P(2) is 2 times an odd number (exact computation, not compiled in this repository). " +
                        "The second branch cannot be dropped: the start 2 reaches 2 in zero steps, and for lam = 1/2 the orbit of 1 is u_k = 3 * 2^k - 2, which never equals 2; that 2 is no u_k for lam = 1/2 is compiled in the registration of this theorem. " +
                        "The factor 2 cannot be replaced by 1: at lam = 1/2 and t = 2, 2 is no u_k and 2 Q(2) = P(2) is even against odd; this example is compiled in the registration of this theorem. " +
                        "The evaluation point mu cannot be replaced by lam: at lam = 2 the start 3 goes to 2 in one step, the orbit of 1 under s -> s / 2 + 2 is 1, 5/2, 13/4, ..., which never contains 3, and 3 Q(2) = 2 P(2) is odd against even (exact computation, not compiled in this repository). " +
                        "The converse is false, so the statement is a necessary condition and not a classification: for lam = 1/2 the start 18 satisfies Inv(18) with P = 9, Q = 1, it is no u_k, and its orbit 18, 8, 3, 1/2, 3, ... enters the cycle {3, 1/2} without reaching 1 or 2 (exact computation, not compiled in this repository).")),
                    Paragraph(Text(
                        "When the second branch has content (the two implications are exact derivations, not compiled in this repository; the statements on the maximal ideal and the localization are hand derivations). " +
                        "If some T in Z[X] has T(mu) = 0 and T(0) odd, for example when lam != 0 is an algebraic integer (reverse the coefficients of its monic minimal polynomial, whose constant term becomes 1), then every element A(mu) / B(mu) of Q(mu) satisfies Inv, with Q = 2 B + T and P = A + (1 + A(0)) T, and the second branch carries no information. " +
                        "If instead every integer polynomial vanishing at mu has an even constant term (including mu transcendental and mu = 0), then (2, mu) is a maximal ideal of Z[mu], Inv(1) fails (otherwise Q - 2 P would vanish at mu with an odd constant term), and Inv(t) is a genuine restriction on t: it says t / 2 = P(mu) / Q(mu) with numerator and denominator units congruent to 1 in the localization of Z[mu] at (2, mu).")),
                    Paragraph(Text(
                        "Two consequences (hand derivations; they are not declarations of this module). " +
                        "First, suppose every integer polynomial vanishing at mu has an even constant term (including mu transcendental, mu = 0, and mu = a/b in lowest terms with a even). " +
                        "A rational t satisfies Inv(t) exactly when its 2-adic valuation is 1: if t = r/s in lowest terms and t Q(mu) = 2 P(mu), then r Q - 2 s P vanishes at mu, so its constant term r Q(0) - 2 s P(0) is even and r is even; with r = 2 r' the polynomial r' Q - s P vanishes at mu, its constant term is even and s is odd, so r' is odd; conversely t = 2 r'/s with r', s odd takes P = r' and Q = s. " +
                        "So for such multipliers every rational start reaching 1 or 2 is a rational u_k or a number of the form 2 times odd over odd. " +
                        "In particular for 0 < lam the start 1/3 never reaches 1 or 2, since u_0 = 1, u_k >= 2 for k >= 1, and 1/3 has 2-adic valuation 0; for example for lam = 1/2 the orbit is 1/3, 5, 3/2, 1/3 (exact computation, not compiled in this repository). " +
                        "This hypothesis excludes algebraic integers lam: reversing the monic minimal polynomial of an algebraic integer gives an integer polynomial vanishing at mu with constant term 1. " +
                        "Second, the non-archimedean form: let L be a field with a non-archimedean absolute value, |2| < 1, and sigma an embedding of Q(lam) into L with |sigma lam| > 1. A start t0 in Q(lam) reaching 1 or 2 is some u_k, or satisfies |sigma t0 - 2| <= |2| max(|sigma lam|^(-1), |2|); for lam > 0 the radius is attained by h(2) and by 2/3, the preimage of 2 under the central step. " +
                        "Both follow from the theorem and a one-step estimate of absolute values.")),
                    Paragraph(Text(
                        "Finer invariants are instances of the theorem at later orbit points (hand derivation; the enumeration reading at the end is exact enumeration, not proof). " +
                        "Every point of an orbit before it reaches 1 or 2 also reaches, so the theorem applies to each orbit point, and solving the two branches of mirrorStep backwards refines it level by level. " +
                        "First level: let t reach, t > 2 and lam != 0, and apply the theorem to t1 = lam (t - 2); this gives t = u_(k+1), or t Q(mu) = 2 (X P + Q)(mu) with equal constant terms. " +
                        "Going back j further central steps with (P, Q) -> (Q, Q + 2 P), the ratio of constant terms Q(0) / P(0) runs through 1, 3, 5/3, 11/5, ..., that is J_(j+2) / J_(j+1) with the Jacobsthal numbers J_n = (2^n - (-1)^n) / 3. " +
                        "Together: a reaching start that is no u_k satisfies t Q(mu) = 2 P(mu) and Q(0) J_(j+1) = P(0) J_(j+2), where j is the number of central steps at the beginning of the orbit. " +
                        "This adds information over the theorem only when every integer polynomial vanishing at mu has constant term divisible by 4; for example for lam = b/a with 4 dividing a, a reaching start 2r/s with t > 2 has r = s mod 4, and one with t < 2 has r = -s mod 4. " +
                        "Each further corner step adds one level; the limit is the backward tree itself. These refinements need no new estimate and no new invariant, and the theorem is the uniform member of this family that holds at every orbit point without case distinction. " +
                        "Exact enumeration: for lam = b/a with a in {4, 8, 12, 16, 20, 24, 32} and b < 24, and starts n/d with n <= 90 and d <= 30, 780 reaching pairs were found; 151 are some u_k, and the other 629 all satisfy the first-level congruence modulo 2^(v2(a)), with 0 violations.")),
                    Paragraph(Text(
                        "Exact enumeration (not proof). The enumeration follows orbits in exact rational arithmetic, with the convention 2 / 0 = 0 at t = 0, and decides Inv exactly for rational mu: if the reduced numerator of mu is even (including mu = 0), a rational t satisfies Inv(t) exactly when its 2-adic valuation is 1; if it is odd, every rational satisfies Inv. " +
                        "For the 111 multipliers lam = a/b with |a| <= 9 and 1 <= b <= 9 (including negative values and 0), starts n/d with |n| <= 24 and 1 <= d <= 24, and at most 300 steps per start: 2897 (multiplier, start) pairs reach 1 or 2, with 0 violations of the theorem, and 75694 pairs give no result within the step or height bound. " +
                        "Among them, the 37 multipliers with even reduced numerator of mu, where the theorem carries information, have 320 reaching pairs and 0 violations, and 141 pairs that satisfy Inv, are no u_k and enter a cycle, counterexamples to the converse such as lam = 1/2, t = 18. " +
                        "A second run over the 68 multipliers lam = a/b with a odd and b in {2, ..., 12} even checked the non-archimedean consequence with L the 2-adic numbers: 1006 reaching pairs, 0 violations.")),
                    Paragraph(Text(
                        "Literature. mirrorStep is a map defined in this repository and the statement is derived in this repository. " +
                        "Adjacent literature checked: Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, whose first three pages were read, treats planar piecewise-affine maps with rational parameters and the growth rates of heights and p-adic exponents of rational orbits, and does not address this statement; " +
                        "the abstracts of Jones and Levy (arXiv:1603.00673), Sookdeo (arXiv:0808.2679) and Juul (arXiv:2302.11736) do not contain this statement, and their bodies were not read. " +
                        "Not finding a source does not show that none exists. No novelty is claimed."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statement: the theorem carries the multiplicative odd-ratio invariant with its three backward polynomial pairs and the induction on the number of steps; it consumes the frozen lemma iterate_nonpos of MirrorLineAddress to exclude successors at most 0.")))));
}
