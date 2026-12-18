using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorDiscCoverDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorDiscCover.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real multiplier lam and an embedding sigma of Q(lam) into C, the rational starts that reach 1 or 2 on the mirror line are exactly those of the trivial list when a family of cells covers 1 and 2, each cell being the set of field elements that satisfy a side condition and whose sigma-images lie in a family of closed discs, s -> s / sigma(lam) + 2 and s -> 2 / (s + 1) send each point of a cell into some cell under explicit inequalities in the centres and radii, and the rational points of the ray lam x avoid every cell; the inequalities are exact disc containments, because inversion maps a closed disc not containing 0 onto a closed disc, and an open ray misses a closed disc exactly under an explicit condition.",
        H("Disc covers: a checkable shape for the invariant set of the ray criterion"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k. " +
                "Let sigma be an embedding of Q(lam) into C, g the generator of Q(lam) (the element lam), y = sigma(g) and tau = 1 / y. " +
                "Write h s = tau s + 2 and c s = 2 / (s + 1); B(z, r) is the closed disc of centre z and radius r.")),
            Paragraph(Text(
                "The question. The frozen ray criterion mirrorStep_hits_iff_of_ray of MirrorConjugateDisc gives the classification of the rational starts from a set U that contains 1 and 2, is mapped into itself by h and by c, and misses the points y x for rational x > 0. " +
                "The frozen sets of that form are a few families: the chain of discs of the one-disc condition, the half-plane and disc union of the two-disc condition, and cone regions. " +
                "For a given y, no statement said how to write down another U and check its three properties. " +
                "This module gives such a shape: U is a union of cells, each cell an intersection of closed discs (cut, in the field, by an arbitrary side condition), and each of the three properties becomes one explicit inequality in centres and radii per requirement.")),
            Paragraph(Text(
                "Literature. That inversion in a circle maps a circle not through the centre of inversion onto a circle not through the centre is a classical fact of elementary geometry, and so are the centre and the radius of the image: " +
                "E. W. Weisstein, Inversion, MathWorld, A Wolfram Resource (mathworld.wolfram.com/Inversion.html), equations (6) to (9), gives, for a circle of centre (x, y) and radius a that does not pass through the inversion centre (x_0, y_0), with inversion radius k, " +
                "the image centre (x_0, y_0) + s ((x, y) - (x_0, y_0)) and the image radius |s| a, where s = k^2 / ((x - x_0)^2 + (y - y_0)^2 - a^2). " +
                "The map u -> 1 / u is the inversion of centre 0 and radius 1 followed by complex conjugation, so these are the data of the inversion lemma below; the lemma states them for closed discs and adds that the image is the whole closed disc. " +
                "The containment criterion, the ray lemma and the disc-cover criterion are derived in this repository; the search covered the frozen mirror-line modules of this repository and the pinned library, " +
                "which has inversion of spheres through the centre and distance formulas for inversion but no image of a closed disc under u -> 1 / u, only a one-way ball containment and no statement on the distance from a ray to a point. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-disc-cover-image-inv"),
                DeclarationHandle.Create(Module + "image_inv_closedBall"),
                H("Inversion of a closed disc"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let w be complex and rho real with |rho| < |w|, and N = |w|^2 - rho^2 > 0. Then the image of B(w, rho) under u -> 1 / u is exactly B(conj w / N, rho / N).")),
                    Paragraph(Text(
                        "Proof. Pointwise bound: let rho < |w| and |u - w| <= rho. Then rho >= 0, N > 0 and u != 0, and 1 / u - conj w / N = (N - conj w u) / (N u). " +
                        "With d = u - w, N - conj w u = -(rho^2 + conj w d), and the identity rho^2 |u|^2 - |rho^2 + conj w d|^2 = (rho^2 - |d|^2)(|w|^2 - rho^2) holds, " +
                        "since |u|^2 = |w|^2 + 2 Re(conj w d) + |d|^2 and |rho^2 + conj w d|^2 = rho^4 + 2 rho^2 Re(conj w d) + |w|^2 |d|^2. " +
                        "The right side is non-negative, so |N - conj w u| <= rho |u|; dividing by N |u| gives |1 / u - conj w / N| <= rho / N. " +
                        "Involution: for 0 <= rho < |w| put w' = conj w / N and rho' = rho / N. Then rho' < |w'|, |w'|^2 - rho'^2 = 1 / N, conj w' / (1 / N) = w and rho' / (1 / N) = rho. " +
                        "The pointwise bound for (w', rho') sends every v with |v - w'| <= rho' to 1 / v in B(w, rho), and v = 1 / (1 / v), so the image is all of B(w', rho'). " +
                        "When rho < 0 both sides are empty; the radius rho / N is then negative.")),
                    Paragraph(Text(
                        "The hypothesis |rho| < |w| cannot be weakened to rho < |w|: at w = 1, rho = -2 the left side is empty, while N = -3 and the right side B(-1/3, 2/3) contains its centre. " +
                        "This example is compiled as the rejected reading of the registration of this theorem. " +
                        "For rho >= |w| > 0 the disc contains 0 and the image is unbounded (hand derivation, not compiled), so the hypothesis is not weaker on that side either. " +
                        "Outside |rho| < |w| the equality holds only at w = 0, rho = 0, where both sides are {0} because 1 / 0 = 0 in Lean; that case is not part of the statement (hand derivation, not compiled)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-disc-cover-containment"),
                DeclarationHandle.Create(Module + "two_div_add_one_closedBall_subset_iff"),
                H("Containment criterion for s -> 2 / (s + 1)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 <= rho < |z + 1|, put w = z + 1 and N = |w|^2 - rho^2 > 0. Then c maps B(z, rho) into B(m, R) if and only if |2 conj w - m N| + 2 rho <= R N.")),
                    Paragraph(Text(
                        "Proof. Put c0 = 2 conj w / N and r0 = 2 rho / N; the right side is |c0 - m| + r0 <= R multiplied by N. " +
                        "By the inversion lemma, the image of B(z, rho) under c is the disc B(c0, r0): translate by 1, invert, multiply by 2. " +
                        "From right to left: for |s - z| <= rho, |2 / (s + 1) - m| <= 2 |1 / (s + 1) - conj w / N| + |c0 - m| <= r0 + |c0 - m| <= R. " +
                        "From left to right, take the far point v = c0 + r0 e with e = (c0 - m) / |c0 - m| when c0 != m and e = 1 otherwise. Then |v - m| = |c0 - m| + r0, which uses rho >= 0, and v / 2 lies in B(conj w / N, rho / N); " +
                        "by surjectivity of the inversion, v / 2 = 1 / u with |u - w| <= rho, and s = u - 1 satisfies |s - z| <= rho and 2 / (s + 1) = v, so the hypothesis gives |v - m| <= R.")),
                    Paragraph(Text(
                        "Necessity. 0 <= rho is needed: at z = 1, rho = -1, m = 0, R = 0 the left side is vacuous and the right side reads 4 - 2 <= 0. " +
                        "rho < |z + 1| is needed: at z = 0, rho = 2, m = 0, R = -10 the left side fails at s = -1, where 2 / 0 = 0 in Lean, and the right side reads 6 <= 30, since N = -3. " +
                        "Both examples are compiled in the registration file of this module: the first as the rejected reading of the registration of this theorem, the second as a separate example. " +
                        "The hypothesis rho < |z + 1| says that the pole -1 lies outside the disc, which is the range where c is a map of the disc; with z = -1, rho = 0 the left side reads |m| <= R in Lean, while the right side always holds. " +
                        "In the remaining case rho >= |z + 1| > 0, R >= 0 both sides fail, since the image is unbounded; the disc then contains the pole, and the statement does not cover it (hand derivations, not compiled). " +
                        "The non-vacuity of the right side is part of the compiled instance below: at z = 1, rho = 1, m = 1, R = 1 it reads 3 <= 3."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-disc-cover-ray"),
                DeclarationHandle.Create(Module + "forall_pos_lt_norm_mul_sub_iff"),
                H("Ray criterion for a disc"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let y != 0, z complex, rho real and P = conj y z. The open ray of points y x, x > 0 real, misses B(z, rho) if and only if Re P <= 0 and rho <= |z|, or rho |y| < |Im P|.")),
                    Paragraph(Text(
                        "Proof. |y x - z|^2 = |y|^2 x^2 - 2 x Re P + |z|^2, and conj y (y x - z) = |y|^2 x - P has imaginary part -Im P. " +
                        "From right to left, first case: Re P <= 0 and x > 0 give |y x - z|^2 >= |y|^2 x^2 + |z|^2 > |z|^2, so |y x - z| > |z| >= rho. " +
                        "Second case: |Im P| <= |y| |y x - z|, so rho |y| < |y| |y x - z|. " +
                        "From left to right, suppose |Im P| <= rho |y|. If Re P > 0, the foot point x = Re P / |y|^2 > 0 gives conj y (y x - z) = -i Im P, so |y x - z| = |Im P| / |y| <= rho, a contradiction; hence Re P <= 0. " +
                        "If rho > |z|, x = (rho - |z|) / |y| > 0 gives |y x - z| <= |y| x + |z| = rho, a contradiction; hence rho <= |z|.")),
                    Paragraph(Text(
                        "The hypothesis y != 0 is needed: at y = z = 0, rho = 0 the left side fails and the first alternative of the right side holds; this example is compiled as the rejected reading of the registration of this theorem. " +
                        "At y = 0 the ray is the single point 0, the left side reads rho < |z| and the right side reads rho <= |z|, so the equivalence fails exactly when rho = |z| (hand derivation, not compiled). " +
                        "The lemma is stated for real x. Quantified over rational x only, the direction from left to right fails when the foot point is irrational and the disc is tangent to the ray there (hand derivation, not compiled).")),
                    Paragraph(Text(
                        "Role. The lemma is the tool that verifies the ray hypothesis of the disc-cover criterion on a cell whose side condition is the whole field: one disc of the cell whose data satisfy the right side is missed by the whole ray. " +
                        "It is not used in the proof of the criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-disc-cover-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_discCover"),
                H("The disc-cover criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let alpha and iota be arbitrary types, possibly infinite, and for each cell a in alpha let J a be a subset of Q(lam), z a i complex centres and rho a i real radii (i in iota). " +
                        "Cell a is the set of t in Q(lam) with t in J a and |sigma(t) - z a i| <= rho a i for every i. Suppose " +
                        "(h1, h2) 1 and 2 lie in cells; " +
                        "(hh) for every point t of a cell a there is a cell b with t / g + 2 in J b such that for every i some j satisfies |tau z a j + 2 - z b i| + |tau| rho a j <= rho b i; " +
                        "(hc) for every point t of a cell a there is a cell b with 2 / (t + 1) in J b such that for every i some j satisfies rho a j < |z a j + 1| and the inequality of the containment criterion with centre z a j, radius rho a j, target centre z b i and target radius rho b i; " +
                        "(hray) for every cell a and every rational x > 0 with g x in J a, some j satisfies rho a j < |y x - z a j|. " +
                        "Then a rational q reaches 1 or 2 under mirrorStep lam if and only if q is on the trivial list. There is no sign condition on lam and no condition y != 0.")),
                    Paragraph(Text(
                        "Proof. Let U' be the union of the cells, a subset of Q(lam), and apply the frozen ray criterion to the identity embedding of Q(lam) into itself. " +
                        "1 and 2 lie in U' by h1 and h2, since sigma(1) = 1 and sigma(2) = 2. " +
                        "Invariance under t -> t / g + 2: for t in cell a take b from hh; sigma(t / g + 2) = tau sigma(t) + 2, and for every i, with j from hh, |tau sigma(t) + 2 - z b i| <= |tau| |sigma(t) - z a j| + |tau z a j + 2 - z b i| <= rho b i. " +
                        "Invariance under t -> 2 / (t + 1): for t in cell a take b from hc; sigma(2 / (t + 1)) = 2 / (sigma(t) + 1), and for every i, with j from hc, |sigma(t) - z a j| <= rho a j gives rho a j >= 0, so the containment criterion from right to left applies. " +
                        "The ray: if g x lay in cell a for a rational x > 0, then sigma(g x) = y x would lie in every disc of cell a, against hray a x. " +
                        "The ray criterion is applied inside Q(lam), so the field element and all its embeddings are available to the side conditions; no case split on the sign of lam is needed.")),
                    Paragraph(Text(
                        "The side condition and the pointwise form. A cell may be cut by any condition on the field element, for instance that its real coordinate lies in an interval, or a condition on another embedding. " +
                        "hh and hc are only required for points of the cell, and the target cell b may be chosen point by point. " +
                        "hray is pointwise: each rational point g x of the ray that satisfies the side condition of a cell must miss at least one disc of that cell, and different points may use different discs.")),
                    Paragraph(Text(
                        "Two specialisations, compiled in the registration file of this module. " +
                        "(i) With J a the whole field for every a, the criterion gives the form in which hh and hc are asked cell by cell, without points, and the ray condition is, for every cell, the right side of the ray lemma for one of its discs; " +
                        "for lam <= 0 that form follows from the frozen mirrorStep_hits_iff, and otherwise y != 0 and the ray lemma from right to left turns its ray condition into hray. " +
                        "(ii) With alpha a single cell, iota empty and J the constant U, the criterion is the frozen ray criterion on L = Q(lam) with the identity embedding, for any choice of the criterion's own sigma.")),
                    Paragraph(Text(
                        "Non-vacuity, compiled as the rejected reading of the registration of this theorem: at lam = -2 with the real embedding, one cell with side condition the whole field and the single disc B(1, 1), every hypothesis holds, " +
                        "hh with equality 1/2 + 1/2 <= 1, hc reading 3 <= 3, and the ray -2 x staying at distance 2 x + 1 > 1 from 1.")),
                    Paragraph(Text(
                        "What the hypotheses are (hand derivations, not compiled). For rho a j >= 0 the inequality in hc is equivalent, by the containment criterion, to c mapping B(z a j, rho a j) into B(z b i, rho b i); " +
                        "for rho a j >= 0 the inequality in hh is equivalent to h mapping the first disc into the second, because h maps B(z, r) onto B(tau z + 2, |tau| r) and B(c, r) lies in B(m, R) exactly when |c - m| + r <= R, both for r >= 0; " +
                        "for rho a j < 0 the source disc is empty, so each containment holds whether or not the inequality does; " +
                        "and on a cell with J a the whole field, the ray lemma makes the right side of its statement for a disc equivalent to the real ray missing that disc. " +
                        "So, relative to the ray criterion, the only losses are the shape of U, a union of intersections of discs cut by side conditions, and that each target constraint is guaranteed by a single source disc. " +
                        "Guaranteeing a target constraint by a non-negative combination of several source discs, or allowing half-planes and disc exteriors as constraints, is strictly more general; both need another representation, by quadratic forms, and are not part of this module. " +
                        "The same index type iota for all cells is no loss: a cell with fewer discs repeats one. " +
                        "h2 is not derived from the other hypotheses: the proof uses 2 in U; whether the conclusion survives without it is not known.")),
                    Paragraph(Text(
                        "The one-disc condition as an instance, compiled as an example in the registration file of this module and not stated as a declaration. Take alpha = the natural numbers, iota a single index, J a the whole field, z k = h^k(1) and rho k = |tau|^k. " +
                        "h1 and h2 hold at cell 0, since |1 - 1| = 0 and |2 - 1| = 1. hh holds from cell k to cell k + 1 with equality, since h^{k+1}(1) = tau h^k(1) + 2. " +
                        "hc is taken with target cell 0, B(1, 1): |tau|^k <= Re h^k(1) holds for k = 0, and for k >= 1 under OneDisc tau, so every point s of B(h^k(1), |tau|^k) has Re s >= 0 and hence |2 / (s + 1) - 1| <= 1; " +
                        "the containment criterion from left to right turns this containment into the inequality of hc. " +
                        "hray holds when Re y <= 0 and y != 0: for k >= 1 every point of the disc has positive real part under OneDisc tau, while Re (y x) <= 0; for k = 0 the only point of B(1, 1) with real part at most 0 is 0, and y x != 0. " +
                        "So the conclusion of the frozen mirrorStep_hits_iff_of_oneDisc follows from this instance when y != 0, that is, when lam != 0; the example has no sign condition on lam. " +
                        "At lam = 0, y = 0 and the ray point 0 lies in B(1, 1), so hray fails at cell 0; the frozen theorem covers that case through mirrorStep_hits_iff (hand derivation, not compiled).")),
                    Paragraph(Text(
                        "A finite shape (hand description; no instance of it is formalised in this module). For tau != 1 take cells a < K with discs (h^a(m_i), |tau|^a r_i) and a last cell, one disc (p, delta) around the fixed point p = 2 / (1 - tau) of h, with all targets of c in cell 0. " +
                        "The step of hh from cell a to cell a + 1 holds with equality for a < K - 1, and from the last cell to itself it reads |tau| delta <= delta; the remaining requirements are finitely many inequalities in the data: " +
                        "the step from cell K - 1 into the last cell, the inequality of hc for each cell, the two memberships and the ray condition of each cell."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the inversion lemma carries the identity rho^2 |u|^2 - |rho^2 + conj w d|^2 = (rho^2 - |d|^2)(|w|^2 - rho^2) and the involution; the containment criterion carries the far-point construction; the ray lemma carries the imaginary part of conj y (y x - z) and the foot point; " +
                "the disc-cover criterion carries the construction of the invariant set inside Q(lam) from the containment criterion from right to left and the triangle inequality.")))));
}
