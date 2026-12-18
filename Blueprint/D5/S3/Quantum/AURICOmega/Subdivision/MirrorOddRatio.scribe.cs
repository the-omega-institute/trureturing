using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorOddRatioDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every real multiplier lam, every real start t and every n, if the n-th point of the orbit of t under the mirror-line reading is 1 or 2, then with mu = lam^(-1) and h(s) = mu s + 2 the start is h^k(1) for some k <= n with lam > 0 when k >= 1, or there are m <= n and integer polynomials P, Q of degree at most n, constant when lam <= 0, with nonnegative coefficients and odd constant terms satisfying 2 (-2)^m (2 P(0) - Q(0)) = P(0) + Q(0), such that Q(mu) > 0 and t Q(mu) = 2 P(mu); the proof is an induction on n that pulls the witness back along the orbit with (X P + Q, Q, 0) for the corner step, (Q, Q + 2 P, m + 1) for the central step and (1, W_k + 1, 1) for a central step onto h^k(1) with k >= 1, where W_0 = 1 and W_(k+1) = X W_k + 2, and excludes successors at most 0, which never reach 1 or 2.",
        H("Odd ratio along the mirror line"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "Write mu = lam^(-1), with the convention mu = 0 for lam = 0, h(s) = mu s + 2 and u_k = h^k(1), so u_0 = 1, u_1 = mu + 2, u_2 = mu^2 + 2 mu + 2. " +
                "Write J_n = (2^n - (-1)^n) / 3 for the Jacobsthal numbers 0, 1, 1, 3, 5, 11, 21, ... " +
                "A rational start x is on the trivial list when x = 1 or 4 (-2)^m (x - 1) = x + 2 for some natural m; the solution for a given m is the m-th point 2 J_(m+1) / J_(m+2) of the list, namely 2, 2/3, 6/5, 10/11, ..., and these starts reach 1 or 2 for every multiplier.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that classify the starts reaching 1 or 2 carry a hypothesis on the multiplier, such as lam <= 0 or a conjugate of lam in a prescribed region, and conclude that only the trivial list reaches; other frozen results show that the trivial list is incomplete for certain families of multipliers; the remaining frozen tools take a given invariant set or another orbit as input. " +
                "None of them gives a necessary condition that holds for every multiplier and restricts the start directly. " +
                "For lam = 1/2 the start 6 goes to 2 in one step and 6 is not on the trivial list, so the criteria whose conclusion is the trivial list do not apply there (hand derivation, not compiled in this repository). " +
                "This module gives such a necessary condition, without any hypothesis on lam or t.")),
            Describe.Lean(
                DescribeId.Create("mirror-odd-ratio-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_imp_iterate_or_odd_ratio"),
                H("Odd-ratio necessary condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam and t be real and n natural, and suppose the n-th point of the orbit of t under mirrorStep lam is 1 or 2. " +
                        "Then t = u_k for some k <= n, with lam > 0 when k >= 1; or there are a natural m <= n and integer polynomials P, Q with the following properties. " +
                        "Both degrees are at most n, and both polynomials are constant unless lam > 0. " +
                        "All coefficients of P and Q are nonnegative. " +
                        "The constant terms p = P(0) and q = Q(0) are odd and satisfy 2 (-2)^m (2 p - q) = p + q. " +
                        "Q(mu) > 0 and t Q(mu) = 2 P(mu), so t = 2 P(mu) / Q(mu).")),
                    Paragraph(Text(
                        "Reading of the conjuncts. The step bounds say that k, m and both degrees are controlled by the number of steps. " +
                        "The sign conditions say that a corner step, which is what raises k or a degree, occurs only for lam > 0. " +
                        "The relation on the constant terms is the homogeneous form of the frozen trivial-list equation 4 (-2)^m (x - 1) = x + 2 at x = 2 p / q: multiplying the relation by 2 and writing 2 p = x q gives 4 (-2)^m (x - 1) q = (x + 2) q. " +
                        "It is equivalent to p : q = J_(m+1) : J_(m+2), so the specialisation 2 p / q of t at mu = 0 is the m-th point of the trivial list. " +
                        "The positivity of Q(mu) makes t = 2 P(mu) / Q(mu) a genuine ratio, so the second branch places t in Q(mu). " +
                        "For lam <= 0 no corner step occurs, so k = 0 and P, Q are the constants p, q with q > 0: the conclusion reads t = 1 or t is on the trivial list. " +
                        "This is the necessity half of the frozen classification for lam <= 0, extended from rational starts to real starts.")),
                    Paragraph(Text(
                        "Proof. Induction on n, for all starts at once; write W_0 = 1 and W_(k+1) = X W_k + 2, so W_k(mu) = u_k, W_k has nonnegative coefficients, degree at most k, and constant term 2 for k >= 1. " +
                        "For n = 0 the start is 1 = u_0, or 2, where (P, Q, m) = (1, 1, 0) gives 2 * 1 * (2 - 1) = 1 + 1 and 2 * 1 = 2 * 1. " +
                        "For n + 1 let t1 = mirrorStep lam t, whose n-th point is 1 or 2, so the conclusion holds for t1 and n by induction. " +
                        "If t1 <= 0, the frozen lemma iterate_nonpos of MirrorLineAddress keeps the whole orbit of t1 at most 0, so it reaches neither 1 nor 2; hence t1 > 0. " +
                        "Corner step, t > 2: t1 = lam (t - 2) > 0 forces lam > 0, so t = mu t1 + 2 = h(t1). If t1 = u_k then t = u_(k+1) with k + 1 <= n + 1. " +
                        "Otherwise (P, Q, m) goes to (X P + Q, Q, 0): t Q(mu) = mu t1 Q(mu) + 2 Q(mu) = 2 (X P + Q)(mu), both constant terms are q, and 2 * 1 * (2 q - q) = q + q; the coefficients stay nonnegative, the degree grows by at most one, and Q(mu) is unchanged. " +
                        "Central step, t <= 2: t1 = 2 / t - 1 > 0 forces t != 0, so t (t1 + 1) = 2. If t1 = u_0 = 1 then t = 1 = u_0. " +
                        "If t1 = u_k with k >= 1, then lam > 0 by the induction hypothesis, and (1, W_k + 1, 1) works: the constant terms are 1 and 3, 2 (-2) (2 - 3) = 1 + 3, W_k + 1 has nonnegative coefficients and degree at most k <= n, (W_k + 1)(mu) = t1 + 1 > 0, and t (W_k + 1)(mu) = 2 * 1. " +
                        "Otherwise (P, Q, m) goes to (Q, Q + 2 P, m + 1): 2 (-2)^(m+1) (2 q - (q + 2 p)) = 4 (-2)^m (2 p - q) = 2 (p + q) = q + (q + 2 p); the coefficients stay nonnegative, the degrees do not grow and stay 0 when both were 0, (Q + 2 P)(mu) = (1 + t1) Q(mu) > 0, and t (Q + 2 P)(mu) = t (1 + t1) Q(mu) = 2 Q(mu). " +
                        "The invariant is written multiplicatively, t Q(mu) = 2 P(mu), so no step divides by Q(mu); its positivity is carried along by the induction.")),
                    Paragraph(Text(
                        "The degenerate cases are covered. For lam = 0 the convention gives mu = 0; a corner step from a reaching start would have t1 = 0, which the argument above excludes. " +
                        "For t = 0 the reading gives 2 / 0 - 1 = -1, and a start t <= 0 never reaches 1 or 2, so the statement holds vacuously there.")),
                    Paragraph(Text(
                        "Necessity and limits. " +
                        "The first branch cannot be dropped: for lam = 1/2, so mu = 2, the start 4 goes to 1 in one step, 4 = u_1, and the second branch fails because 4 Q(2) is 4 times an odd number while 2 P(2) is 2 times an odd number (hand derivation, not compiled in this repository). " +
                        "The second branch cannot be dropped: the start 2 reaches 2 in zero steps, and for n = 0 the first branch allows only t = 1; this is compiled in the registration of this theorem. " +
                        "The factor 2 cannot be replaced by 1: at lam = 1/2, n = 0 and t = 2, the degree bound makes P and Q constants p, q, and 2 q = p is even against odd; this example is compiled in the registration of this theorem. " +
                        "The evaluation point mu cannot be replaced by lam: at lam = 2 the start 3 goes to 2 in one step, u_0 = 1 and u_1 = 5/2 differ from 3, and 3 Q(2) = 2 P(2) is odd against even (hand derivation, not compiled in this repository). " +
                        "The converse is false, so the statement is a necessary condition and not a classification: for lam = 1/2 and n = 3 the start 18 satisfies the second branch with P = X^3 + 1, Q = 1 and m = 0, it is no u_k = 3 * 2^k - 2, and its orbit 18, 8, 3, 1/2, 3, ... enters the cycle {3, 1/2} without reaching 1 or 2 (hand derivation, not compiled in this repository).")),
                    Paragraph(Text(
                        "Strictness of the conjuncts (each separating example is a hand derivation, not compiled in this repository). " +
                        "Positivity of Q(mu): if some T in Z[X] has T(mu) = 0 and T(0) odd, then P = Q = T satisfies the odd constant terms and t Q(mu) = 2 P(mu) for every real t; for lam = 1, T = X - 1, the start t = sqrt 2 satisfies that form, while 0 < Q(1) forces t = 2 P(1) / Q(1) to be rational. " +
                        "The relation on the constant terms: for lam = 1/8, so mu = 8, the start t = 2/5 satisfies the remaining conditions of the second branch with P = 1 and Q = 5, whose constant terms are odd; any admissible pair has Q(8) = 5 P(8), so p / q is 5 modulo 8, while the ratios J_(m+1) / J_(m+2) lie in {1, 3, 7} modulo 8. " +
                        "Nonnegative coefficients: for mu positive and transcendental, n >= 1 and t = 2 (1 - mu), the pair P = 1 - X, Q = 1 satisfies the other conditions with m = 0; for any pair, t Q(mu) = 2 P(mu) forces the identity P = (1 - X) Q, so P(1) = 0, while nonnegative coefficients and P(0) odd give P(1) >= P(0) > 0. " +
                        "Step bounds: for n = 0 and lam = 1/2 the start t = 6 satisfies the second branch without the bounds, with P = X + 1, Q = 1 and m = 0; with them n = 0 allows only t in {1, 2}.")),
                    Paragraph(Text(
                        "Where the refinement stops (hand derivation). " +
                        "Along an orbit the pairs (P, Q) evolve under the two matrices (P, Q) -> (X P + Q, Q) and (P, Q) -> (Q, Q + 2 P), starting from the seeds (1, 1) and (1, W_k + 1); the reaching starts are the values at mu of these orbits. " +
                        "Every condition closed under the two matrices and satisfied by the seeds gives a necessary condition, and there is no last such condition: the limit is the backward tree itself, whose relational form is the frozen MirrorConjugateDisc.mem_of_reflTransGen. " +
                        "The statement records the closed conditions on the quantities it names: the step counts, the constant terms, the signs of the coefficients and Q(mu); the condition on the constant terms is complete, being the specialisation of the reaching set at mu = 0, the trivial list. " +
                        "Known refinements that are not stated: first, the coefficientwise shape modulo 2, where on the branch reaching 2 one has Q = 1 and P = 1 + X + ... + X^j modulo 2, with j the number of corner steps at the beginning of the orbit; second, two multiplicative invariants, since (P + Q)(2) doubles and (2 P - Q)(-1) changes sign at every step (for mu = 2 the maps h and s -> 2 / (s + 1) share the fixed point -2, for mu = -1 the fixed point 1). " +
                        "The residue form of the second family on the face reading is the frozen module FaceResidue.")),
                    Paragraph(Text(
                        "When the second branch has content. With 0 < Q(mu) the second branch places t in Q(mu). " +
                        "The following two facts concern the part of the second branch made of the odd constant terms, Q(mu) != 0 and t Q(mu) = 2 P(mu) (hand derivations, not compiled in this repository). " +
                        "If some T in Z[X] has T(mu) = 0 and T(0) odd, for example when lam != 0 is an algebraic integer (reverse the coefficients of its monic minimal polynomial, whose constant term becomes 1), then every element A(mu) / B(mu) of Q(mu) satisfies that part, with Q = 2 B + T and P = A + (1 + A(0)) T. " +
                        "If instead every integer polynomial vanishing at mu has an even constant term (including mu transcendental and mu = 0), then (2, mu) is a maximal ideal of Z[mu], t = 1 fails that part (otherwise Q - 2 P would vanish at mu with an odd constant term), and that part is a genuine restriction on t: it says t / 2 = P(mu) / Q(mu) with numerator and denominator units congruent to 1 in the localization of Z[mu] at (2, mu).")),
                    Paragraph(Text(
                        "Two consequences (hand derivations; they are not declarations of this module). " +
                        "First, suppose every integer polynomial vanishing at mu has an even constant term (including mu transcendental, mu = 0, and mu = a/b in lowest terms with a even). " +
                        "A rational t admits integer polynomials P, Q with odd constant terms and t Q(mu) = 2 P(mu) exactly when its 2-adic valuation is 1: if t = r/s in lowest terms and t Q(mu) = 2 P(mu), then r Q - 2 s P vanishes at mu, so its constant term r Q(0) - 2 s P(0) is even and r is even; with r = 2 r' the polynomial r' Q - s P vanishes at mu, its constant term is even and s is odd, so r' is odd; conversely t = 2 r'/s with r', s odd takes P = r' and Q = s. " +
                        "So for such multipliers every rational start reaching 1 or 2 is a rational u_k or a number of the form 2 times odd over odd. " +
                        "In particular for 0 < lam the start 1/3 never reaches 1 or 2, since u_0 = 1, u_k >= 2 for k >= 1, and 1/3 has 2-adic valuation 0; for example for lam = 1/2 the orbit is 1/3, 5, 3/2, 1/3 (hand derivation, not compiled in this repository). " +
                        "This hypothesis excludes nonzero algebraic integers lam: reversing the monic minimal polynomial of a nonzero algebraic integer gives an integer polynomial vanishing at mu with constant term 1; lam = 0 is an algebraic integer, and mu = 0 satisfies the hypothesis. " +
                        "Second, the non-archimedean form: let L be a field with a non-archimedean absolute value, |2| < 1, and sigma an embedding of Q(lam) into L with |sigma lam| > 1. A start t0 in Q(lam) reaching 1 or 2 is some u_k, or satisfies |sigma t0 - 2| <= |2| max(|sigma lam|^(-1), |2|); for lam > 0 the radius is attained by h(2) and by 2/3, the preimage of 2 under the central step. " +
                        "The first consequence is a 2-adic parity argument on the constant terms; the second follows from the theorem and a one-step estimate of absolute values.")),
                    Paragraph(Text(
                        "Literature. mirrorStep is a map defined in this repository and the statement is derived in this repository. " +
                        "Adjacent literature checked: Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, whose first three pages were read, treats planar piecewise-affine maps with rational parameters and the growth rates of heights and p-adic exponents of rational orbits, and does not address this statement; " +
                        "the abstracts of Jones and Levy (arXiv:1603.00673), Sookdeo (arXiv:0808.2679) and Juul (arXiv:2302.11736) do not contain this statement, and their bodies were not read. " +
                        "Not finding a source does not show that none exists. No novelty is claimed."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statement: the theorem carries the multiplicative odd-ratio invariant with its step bounds, sign conditions, nonnegative coefficients, trivial-list relation on the constant terms and positive denominator, its three backward polynomial triples and the induction on the number of steps; it consumes the frozen lemma iterate_nonpos of MirrorLineAddress to exclude successors at most 0.")))));
}
