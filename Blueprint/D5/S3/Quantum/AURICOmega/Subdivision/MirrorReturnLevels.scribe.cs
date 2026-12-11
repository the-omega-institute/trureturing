using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorReturnLevelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorReturnLevels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With the thresholds e_k of the corner step u -> lam (u - 2) (e_0 = 0, e_{k+1} = e_k / lam + 2) and the centres c_k (c_0 = 1, c_{k+1} = c_k / y + 2), where y = sigma(lam) for an embedding sigma of Q(lam) into C, for lam > 0 and y != 0 the first-return condition at a pair (t, z) holds if and only if z lies outside the closed unit disc about 1 when t <= 2 and outside the closed disc of radius |y|^-(k+1) about c_{k+1} when e_{k+1} < t <= e_{k+2}; so, given a set U in the closed right half-plane that contains 1 and 2 and is mapped into itself by s -> s / y + 2 and by s -> 2 / (s + 1), the rational starts that reach 1 or 2 are exactly those of the trivial list when, level by level, the points y x and, after one central step, s / y - 1 for rational x and s keep away from these discs, and this holds whenever lam, Re y and |Im y| satisfy four explicit inequalities.",
        H("Return levels: the first-return criterion as discs missed by real segments"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k. " +
                "Let sigma be an embedding of Q(lam) into C and y = sigma(lam), the image of the generator; write tau = 1 / y, rho = |tau|, u = |y|, m = |y|^2, a = Re y and b = |Im y|. " +
                "An invariant set is a set U of C that contains 1 and 2 and is mapped into itself by h s = s / y + 2 and by c s = 2 / (s + 1). " +
                "Write F t = lam (t - 2) and G z = y (z - 2) for the corner step and its conjugate, e_k = returnLevel lam k (e_0 = 0, e_{k+1} = e_k / lam + 2) and c_k = levelCentre y k (c_0 = 1, c_{k+1} = tau c_k + 2); the c_k are the centres of the discs of the frozen OneDisc condition of MirrorConjugateDisc.")),
            Paragraph(Text(
                "The first-return criterion mirrorStep_hits_iff_of_firstReturn of MirrorFirstReturn reduces the conclusion that only the trivial starts hit to a hypothesis on orbits: for every positive rational x some step of the paired orbit of (lam x, y x) satisfies FirstReturnOutside. " +
                "That condition is quantified over the number of corner steps taken before the real coordinate, if and when it does, first returns to a value at most 2, and cannot be checked directly from the numbers lam and y.")),
            Paragraph(Text(
                "The idea. For lam > 0 the number of corner steps before the first return is read off from the thresholds e_k: a real point t > 2 returns after exactly k + 1 corner steps when e_{k+1} < t <= e_{k+2}. " +
                "For y != 0 the condition on the conjugate at that return is that it lies outside one disc of the one-disc family: the conjugate moved by k + 1 steps G is outside the closed unit disc about 1 exactly when the unmoved one is outside the closed disc of radius rho^{k+1} about c_{k+1}. " +
                "So the hypothesis of the first-return criterion becomes, level by level, the statement that a real segment, or its image on a line, misses a disc. " +
                "Norm bounds and real-part bounds then propagate from one level to all later levels, and four inequalities in lam, Re y and |Im y| cover all levels.")),
            Paragraph(Text(
                "Two identities, for lam > 0 and y != 0. " +
                "(i) F^j(t) <= e_k if and only if t <= e_{k+j}, and likewise with strict inequalities. By induction on j: F^{j+1}(t) = F^j(F t) <= e_k if and only if lam (t - 2) <= e_{k+j}, that is t <= e_{k+j} / lam + 2 = e_{k+j+1}. Moreover e_{k+1} - e_k = 2 lam^{-k} > 0, so e is strictly increasing, and e_1 = 2. " +
                "(ii) G^j(z) - 1 = y^j (z - c_j). By induction on j: G^{j+1}(z) - 1 = y^j (G z - c_j) = y^j (y (z - 2) - c_j) = y^{j+1} (z - 2 - tau c_j) = y^{j+1} (z - c_{j+1}). Hence 1 < |G^j(z) - 1| if and only if rho^j < |z - c_j|.")),
            Paragraph(Text(
                "Literature. The statements are derived in this repository; the search covered the frozen mirror-line modules of this repository and their registered layers. " +
                "No source was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-return-level"),
                DeclarationHandle.Create(Module + "returnLevel"),
                H("Return thresholds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "returnLevel lam k is the k-th iterate of t -> t / lam + 2 at 0: e_0 = 0, e_1 = 2 and e_{k+1} = e_k / lam + 2. " +
                        "For lam > 0 a point t > 2 takes exactly k + 1 corner steps before it is first at most 2 when e_{k+1} < t <= e_{k+2}."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-level-centre"),
                DeclarationHandle.Create(Module + "levelCentre"),
                H("Centres of the level discs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "levelCentre y k is the k-th iterate of s -> s / y + 2 at 1: c_0 = 1 and c_{k+1} = c_k / y + 2. " +
                        "These are the centres of the discs of the frozen OneDisc condition; the disc of level k has radius rho^k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-iff-levels"),
                DeclarationHandle.Create(Module + "firstReturnOutside_iff_levels"),
                H("Level form of the first-return condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For lam > 0 and y != 0, FirstReturnOutside lam y (t, z) holds if and only if z lies outside the closed unit disc about 1 when t <= 2, and, for every natural k, z lies outside the closed disc of radius rho^{k+1} about c_{k+1} when e_{k+1} < t <= e_{k+2}.")),
                    Paragraph(Text(
                        "Proof. FirstReturnOutside lam y (t, z) says: for every j, if F^i(t) > 2 for all i < j and F^j(t) <= 2, then 1 < |G^j(z) - 1|. " +
                        "By (i), F^j(t) <= 2 is t <= e_{j+1}, and for j >= 1, since e is increasing, F^i(t) > 2 for all i < j is t > e_j. " +
                        "The case j = 0 gives the first condition; the case j = k + 1 gives the second by (ii). Both directions use the same equivalences.")),
                    Paragraph(Text(
                        "Relation to the frozen statements (hand derivations, not compiled). The statement is an equivalence. " +
                        "The hypothesis y != 0 cannot be dropped: for y = 0, G^j(z) = 0 for j >= 1, so the left side fails at every return with j >= 1, while the right side asks only 0 < |z - 2|; for instance lam = 1, t = 3, z = 0. " +
                        "The hypothesis lam > 0 cannot be dropped: for lam = 0, y = 1 and (t, z) = (3, 3), the left side asks at j = 1 for 1 < |1 - 1|, while both premises of the right side fail, since e_k = 2 for k >= 1 when the inverse of 0 is read as 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_returnLevels"),
                H("The criterion on the levels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let U be an invariant set in the closed right half-plane. Suppose: " +
                        "(hray) for every k and rational x with e_{k+1} < lam x <= e_{k+2}, rho^{k+1} < |y x - c_{k+1}|; " +
                        "(hcen) for every rational s with lam <= s <= 3 lam and m <= s a, u < |s - 2 y|; " +
                        "(hlev) for every k and rational s with 3 lam + e_k < s <= 3 lam + e_{k+1} and m <= s a, rho^k < |s - 3 y - c_k|. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. There is no sign condition on lam.")),
                    Paragraph(Text(
                        "Proof. For lam <= 0 this is the frozen mirrorStep_hits_iff. Let lam > 0; then y != 0, since sigma is a field homomorphism and lam != 0. " +
                        "For a positive rational x write t = lam x and z = y x, and check the hypothesis of mirrorStep_hits_iff_of_firstReturn. " +
                        "If t > 2, take n = 0: by the level form, the condition at t <= 2 does not apply, and the condition at e_{k+1} < t <= e_{k+2} is hray k x. " +
                        "If t <= 2 and 1 < |z - 1|, take n = 0: the case j = 0 holds, and for j >= 1 the premise fails at i = 0. " +
                        "If t <= 2 and |z - 1| <= 1, take n = 1 and write s = 2 / x. Then t <= 2 is lam <= s, and |y x - 1| <= 1 is m x <= 2 a, that is m <= s a. " +
                        "The pair at step 0 is not (2, 2): otherwise lam x = y x = 2, so y = lam = s, and hcen at s = lam gives |y| < |lam - 2 lam| = |y|. " +
                        "The pair at step 1 is (T, Z) = (s / lam - 1, s tau - 1), and the level form asks for two things. " +
                        "If T <= 2, that is s <= 3 lam, hcen gives |y| < |s - 2 y|, that is 1 < rho |s - 2 y| = |s tau - 2| = |Z - 1|. " +
                        "If e_{k+1} < T <= e_{k+2}, then, since lam e_{k+1} = e_k + 2 lam, this is 3 lam + e_k < s <= 3 lam + e_{k+1}; hlev k s gives rho^k < |s - 3 y - c_k|, and multiplying by rho gives rho^{k+1} < |tau (s - 3 y - c_k)| = |s tau - 1 - (tau c_k + 2)| = |Z - c_{k+1}|.")),
                    Paragraph(Text(
                        "Relation to the frozen statements (hand derivation, not compiled). For lam > 0 and every rational x > 0, the three hypotheses together say that FirstReturnOutside holds at (lam x, y x) or at the next pair: for lam x > 2 the two are the same condition, and for lam x <= 2 the first is 1 < |y x - 1|. " +
                        "So this is the first-return criterion restricted to n <= 1 and written out for rational x, which are exactly the starts the conclusion is about; its content is (i), (ii) and the substitution s = 2 / x for the central step. Larger n are not part of this module. " +
                        "The premises lam x <= e_{k+2}, lam <= s and m <= s a only weaken the hypotheses; none of them is dropped. " +
                        "Any invariant U in the closed right half-plane serves, for instance the union of discs given by the frozen oneDisc_invariant when OneDisc (1 / y) holds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-ray-norm"),
                DeclarationHandle.Create(Module + "rayLevel_of_norm"),
                H("Ray levels from a norm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 and lam <= |y|, and suppose |c_{J+1}| + rho^{J+1} <= (u / lam) e_{J+1} for some J. Then for every k >= J and every real x with e_{k+1} < lam x, rho^{k+1} < |y x - c_{k+1}|.")),
                    Paragraph(Text(
                        "Proof. Write nu = u / lam >= 1. For k >= J, |c_{k+1}| + rho^{k+1} <= nu e_{k+1}: the case k = J is the hypothesis, and |c_{k+2}| + rho^{k+2} <= rho (|c_{k+1}| + rho^{k+1}) + 2 <= rho nu e_{k+1} + 2 <= nu e_{k+1} / lam + 2 nu = nu e_{k+2}, using rho = 1 / u <= 1 / lam and nu >= 1. " +
                        "If lam x > e_{k+1} then x > 0 and |y x - c_{k+1}| >= u x - |c_{k+1}| > nu e_{k+1} - |c_{k+1}| >= rho^{k+1}.")),
                    Paragraph(Text(
                        "The hypothesis lam <= |y| is what the induction step uses. The hypotheses lam > 0 and lam <= |y| and the strictness of e_{k+1} < lam x are all needed (float readings, not compiled): " +
                        "without lam > 0, at lam = -0.3710, y = -0.5120 + 1.1606i and J = k = 1, lam <= |y| and the norm bound hold (1.99 <= 11.59), and at x = -1.01, where lam x = 0.375 > e_2 = -3.39, |y x - c_2| = 0.467 < rho^2 = 0.621; " +
                        "without lam <= |y|, at lam = 1.028004961591803, y = 0.05814549036095458 - 0.8457308732884531i and J = 7 the norm bound holds (6.50 <= 12.00) and the conclusion fails at k = 16; " +
                        "the strict inequality in e_{k+1} < lam x is needed, since at y = 1, lam = 1/2, J = 0 and x = 4 the norm bound reads 4 <= 4, lam x = e_1 = 2, and |y x - c_1| = |4 - 3| = 1 = rho."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-central-re"),
                DeclarationHandle.Create(Module + "centralLevel_of_re"),
                H("Real-ray levels from a real-part bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0, lam <= |y| and lam^K <= |y|^{K+1}, and suppose Re (3 y + c_K) + rho^K <= 3 lam + e_K. Then for every k >= K and every real s with 3 lam + e_k < s, rho^k < |s - 3 y - c_k|.")),
                    Paragraph(Text(
                        "Proof. c_{k+1} - c_k = tau^k (tau + 1): for k = 0 by computation, and the induction step multiplies by tau. Hence Re c_{k+1} <= Re c_k + rho^k (rho + 1). " +
                        "For k >= K, Re (3 y + c_k) + rho^k <= 3 lam + e_k: the case k = K is the hypothesis; in the induction step the left side grows by at most rho^k (rho + 1) + rho^{k+1} - rho^k = 2 rho^{k+1} and the right side by 2 lam^{-k}, and rho^{k+1} <= lam^{-k} is lam^k <= u^{k+1}, which holds for k >= K by lam^K <= u^{K+1} and lam <= u. " +
                        "If s > 3 lam + e_k then |s - 3 y - c_k| >= s - Re (3 y + c_k) > rho^k.")),
                    Paragraph(Text(
                        "The hypotheses lam <= |y| and lam^K <= |y|^{K+1} together say that lam^k <= |y|^{k+1} for every k >= K, which the induction step uses. Each is needed (float readings, not compiled): " +
                        "at lam = 0.3031, y = 0.2464 - 0.2194i and K = 5, lam <= |y| and the real-part bound hold, lam^5 <= |y|^6 fails, and the conclusion fails at k = 9; " +
                        "at lam = 2.2819, y = 1.1538 - 0.027i and K = 0, lam^0 <= |y| and the real-part bound hold, lam <= |y| fails, and the conclusion fails at k = 4. lam > 0 is needed as well: at lam = -0.2249, y = 0.0524 - 0.4164i and K = 5, lam <= |y|, lam^5 <= |y|^6 and the real-part bound (160.2 <= 637.9) hold, and the conclusion fails at k = 10 (the distance from 3 y + c_10 to the admissible s is 5745, against rho^10 = 5899)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-return-levels-region"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_levelRegion"),
                H("The explicit region"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let U be an invariant set in the closed right half-plane, and suppose " +
                        "(hray) lam (1 + u) <= m, or lam^2 (1 + u) <= u^3 and m < 2 b (m + a); " +
                        "(hcen) 3 lam a < m, or m < 4 b^2, or 3 lam <= 2 a and m < (2 a - 3 lam)^2 + 4 b^2; " +
                        "(hI) u < b (3 m - 1); " +
                        "(hdeep) lam a (3 m^2 + 2 m + 2 a) <= (3 lam^2 + 2) m^2, or m < b (3 m^2 - 2 m - 2 a) and lam^2 (3 a u^3 + 2 m + 2 u + 2) <= u^3 (3 lam^3 + 2 lam + 2). " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. There is no sign condition on lam.")),
                    Paragraph(Text(
                        "Proof. For lam <= 0 this is the frozen mirrorStep_hits_iff. Let lam > 0; the three hypotheses of the criterion on the levels are checked for all real x and s, hence in particular for rational ones. " +
                        "From hI: b > 0, 3 m - 1 > 0 and u < b (3 m - 1) <= u (3 m - 1), so m > 2/3. Both cases of hray give lam <= u, and also lam^2 <= u^3 and lam^3 <= u^4.")),
                    Paragraph(Text(
                        "Ray levels. In the first case of hray, |c_1| + rho <= 2 + 2 rho <= 2 u / lam = nu e_1, which is lam (1 + u) <= m, and the ray levels from a norm bound with J = 0 give all levels. " +
                        "In the second case, level 0 uses the imaginary part: |y x - c_1| = u |x - tau (tau + 2)| >= u |Im (tau^2 + 2 tau)| = 2 u b (m + a) / m^2 > 1 / u = rho; " +
                        "the levels k >= 1 use the norm bound with J = 1, since |c_2| + rho^2 <= 2 + 2 rho + 2 rho^2 <= (u / lam)(2 + 2 / lam) = nu e_2 by lam <= u and lam^2 (1 + u) <= u^3.")),
                    Paragraph(Text(
                        "After the central step (lam <= s <= 3 lam, m <= s a, to show u < |s - 2 y|). If 3 lam a < m, the premise fails: for a <= 0, s a <= 0 < m, and for a > 0, s a <= 3 lam a < m. " +
                        "If m < 4 b^2, then |s - 2 y| >= 2 b > u. In the third case s <= 3 lam <= 2 a and |s - 2 y|^2 >= (2 a - 3 lam)^2 + 4 b^2 > m.")),
                    Paragraph(Text(
                        "Real ray, level 0 (3 lam < s <= 3 lam + 2, m <= s a, to show 1 < |s - 3 y - 1|). If 9 b^2 > 1 the imaginary part suffices. " +
                        "Otherwise b <= 1/3, and hI gives u < (3 m - 1) / 3, so 3 u^2 - 3 u - 1 > 0, u > 5/4 and a^2 = m - b^2 > 25/16 - 1/9; the premise gives a > 0, so a > 7/6. It suffices that 3 a - 1 - 3 lam > 1, since then s - 3 a - 1 <= 3 lam + 1 - 3 a < -1. " +
                        "In the first case of hcen, 3 lam a < m <= a^2 + 1/9 gives 3 lam < a + 1 / (9 a), so 3 a - 1 - 3 lam > 2 a - 1 - 1 / (9 a) > 1; the second case, m < 4 b^2 <= 4/9, contradicts m > 25/16; " +
                        "in the third case (2 a - 3 lam)^2 > m - 4 b^2 >= a^2 - 1/3 >= (2 - a)^2, using a >= 13/12, and with 2 a - 3 lam >= 0 this gives 2 a - 3 lam > 2 - a.")),
                    Paragraph(Text(
                        "Real ray, level 1. |Im (s - 3 y - c_1)| = |3 Im y + Im tau| = b (3 m - 1) / m > u / m = rho, which is hI.")),
                    Paragraph(Text(
                        "Real ray, levels k >= 2. The first case of hdeep is Re (3 y + c_2) + rho^2 <= 3 lam + e_2, with c_2 = tau^2 + 2 tau + 2, after multiplying both sides by lam m^2 and using a^2 - b^2 + m = 2 a^2; the real-ray levels from a real-part bound with K = 2 give all levels k >= 2. " +
                        "In the second case, level 2 uses the imaginary part, |Im (3 y + c_2)| = b |3 m^2 - 2 m - 2 a| / m^2 > 1 / m = rho^2, and the levels k >= 3 use the real-part bound with K = 3: " +
                        "Re (3 y + c_3) + rho^3 <= 3 a + |c_3| + rho^3 <= 3 a + 2 + 2 rho + 2 rho^2 + 2 rho^3 <= 3 lam + 2 + 2 / lam + 2 / lam^2 = 3 lam + e_3, the last step being the second inequality of that case after multiplying by lam^2 u^3.")),
                    Paragraph(Text(
                        "What the four inequalities are. Each is a sufficient condition only. The exact condition at each level is that a real segment misses a disc, which is what the criterion on the levels states; " +
                        "this theorem uses the norm bound or the imaginary part at the first ray level for the ray, and the imaginary part at real-ray levels 1 and 2 with a real-part bound from level 2 or 3 on. " +
                        "Using the imaginary part on more levels and the real-part bound later gives larger explicit regions by the same three statements; they are not part of this module.")),
                    Paragraph(Text(
                        "Each inequality is used by this method (float readings, not compiled). At each of the following parameter points the other three inequalities hold, this one fails, and a hypothesis of the criterion on the levels fails: " +
                        "for hray, lam = 0.9 and y = -0.29 + 0.8i (ray level 45); for hcen, lam = 0.72 and y = 1.5 + 0.7i; for hI, lam = 0.12 and y = 2.43 + 0.09i (real-ray level 1); for hdeep, lam = 0.443191 and y = 1.132886 + 0.421168i (hdeep fails with margin about -0.293; OneDisc (1 / y) holds, so an invariant U exists). " +
                        "At the hray point Re y < 0 and no invariant U satisfying the half-plane condition was found, so that point only shows that this method uses hray; whether hray is necessary on parameters admitting an invariant U is not known. " +
                        "Whether the conclusion survives dropping any one of the four inequalities is not known.")),
                    Paragraph(Text(
                        "Remark for lam <= 1/3 (hand derivation, not compiled; stated as a remark, not as a theorem). If lam <= 1/3, Re y < 2 and hI holds, then hray, hcen and hdeep hold. " +
                        "hray, first case: m > 2/3 gives 3 u^2 - u - 1 >= 0, so lam (1 + u) <= (1 + u) / 3 <= m. " +
                        "hcen, first case: hI implies m > a (otherwise a >= m, so m <= 1 and b^2 = m - a^2 <= m (1 - m), and hI squared gives 1 < (1 - m)(3 m - 1)^2, whose right side is at most 32/81 on (2/3, 1]); so a <= 0 or 3 lam a <= a < m. " +
                        "hdeep for u < 8/5, first case: with B = a (3 m^2 + 2 m + 2 a) it asks 3 m^2 lam^2 - B lam + 2 m^2 >= 0. For a <= 0, B <= 0; for B < 2 m^2, B lam < 2 m^2; otherwise the left side decreases on (0, 1/3] and it suffices that B <= 7 m^2: " +
                        "for u >= 1 this follows from a < u as (u - 1)(3 u^2 - 4 u - 2) <= 0, and for u < 1 hI gives a^2 < m (1 - (3 m - 1)^{-2}) < 3 m / 4, which reduces it to (3 sqrt 3 / 2) u^3 - 7 u^2 + sqrt 3 u + 3/2 <= 0, true on [sqrt (2/3), 1]. " +
                        "hdeep for u >= 8/5, second case: hI gives b > u / (3 m - 1), which with a <= u reduces the first inequality to 3 u^3 - 3 u^2 - 2 u - 1 >= 0; lam^2 <= 1/9 and a < 2 reduce the second to 6 u^3 + 2 u^2 + 2 u + 2 <= 18 u^3. " +
                        "The case Re y >= 2 with Im y != 0 is covered by the frozen mirrorStep_hits_iff_of_right of MirrorConeCriterion.")),
                    Paragraph(Text(
                        "Float readings, not results. On 2,271,876 random samples with lam <= 1/3, Re y < 2 and hI, the three inequalities held, also when split at u = 8/5. " +
                        "On 300,000 random samples with lam in (0, 1/3] and hI, no hypothesis of the criterion on the levels failed. With hI alone, the smallest lam found by random search at which a hypothesis of the criterion on the levels fails is about 0.3842 (y about 1.4747 + 0.2614i, on the boundary of hI, failing at real-ray level 2), so 1/3 is not the limit of this method. " +
                        "On 500,000 random samples satisfying the four inequalities (lam in (0.005, 1.5), 0.55 <= |y| <= 8, argument in (0, pi)), the three hypotheses of the criterion on the levels were checked level by level, through the distance from the segment to the centre, until e_k > 10^13, with no failure; 426,505 of them used the first case of hdeep and 73,495 the second. " +
                        "The induction of the ray levels from a norm bound showed no counterexample on 99,978 samples, and that of the real-ray levels on 100,000 samples.")),
                    Paragraph(Text(
                        "The invariant set. The theorem needs no new invariant set: any U in the closed right half-plane serves, for instance the union of discs given by the frozen oneDisc_invariant when OneDisc (1 / y) holds."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "A further remark (hand derivation, not compiled). In the first-return criterion of MirrorFirstReturn the closed unit disc about 1 can be replaced by any set D with 2 in D and 2 / (s + 1) in D for every s in U, with the same proof: if the orbit hits at the return point u, the conjugate w of u is 1 or 2, and 1 = 2 / (1 + 1) with 1 in U, so w is in D; otherwise the next point v = 2 / u - 1 hits, so its conjugate is in U, and w = 2 / (sigma v + 1) is in D. " +
                "This module uses the disc because the level form (ii) is a statement about discs.")),
            Paragraph(Text(
                "Classification of the statements: the level form carries the identities (i) and (ii); the criterion on the levels carries the substitution s = 2 / x for the central step and the exclusion of the pair (2, 2); the two propagation statements carry the inductions of the norm bound and of the real-part bound; the explicit region carries the imaginary-part computations at ray level 0 and real-ray levels 1 and 2, the step at real-ray level 0 from hI and hcen, and the norm bound at level 3.")))));
}
