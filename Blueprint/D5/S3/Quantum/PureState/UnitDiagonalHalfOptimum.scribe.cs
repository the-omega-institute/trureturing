using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class UnitDiagonalHalfOptimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum";

    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/QuantumGeometry/feng2002inconclusive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A unit-diagonal matrix that dominates a real diagonal matrix trades the mean of that diagonal against its mean off-diagonal entry, and the balanced optimum is one half in every dimension.",
        H("Why the balanced optimum is one half"),
        Blocks(
            Paragraph(Text(
                "Throughout, the index set is finite with d ≥ 2 elements, C is a complex matrix with every diagonal entry equal to one, "
                    + "and p is a real vector, with no sign condition, whose diagonal matrix diag(p) is at most C in the Loewner order: C − diag(p) is positive semidefinite. "
                    + "This makes C Hermitian. Write p̄ for the mean of p, v(C) for the mean off-diagonal entry, I for the identity and J for the matrix with every entry one. "
                    + "The condition d ≥ 2 is needed for off-diagonal entries to exist, and without the unit diagonal the bounds fail: 2J + I dominates the identity while its off-diagonal mean is two.")),
            Describe.Lean(
                DescribeId.Create("off-diagonal-mean"),
                DeclarationHandle.Create(Module + ".offDiagonalMean"),
                H("The mean off-diagonal entry"),
                StatementSource.FromAuthor(Disp(Seq(V(), Sp, Eq, Sp, OverPairs(), Sum, Underscore, Grp(OffPair()), Sp, Re, Sp, Entry()))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The definition averages real parts over the ordered pairs i ≠ j. The first clause of the next theorem shows that, "
                        + "under the standing hypotheses, this real number is the complex average itself."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("range"),
                DeclarationHandle.Create(Module + ".offDiagonalMean_range"),
                H("Two linear bounds"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Hypotheses(), Sp, Rightarrow),
                    Seq(OverPairs(), Sum, Underscore, Grp(OffPair()), Sp, Entry(), Eq, V(), Sp, Land),
                    Seq(Minus, Frac, Grp(D(1), Minus, PBar()), Grp(F.Id("d"), Minus, D(1)), Sp, Le, Sp, V(), Sp, Le, Sp,
                        D(1), Minus, PBar()),
                ]))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Hermitian symmetry pairs the entry at (i,j) with its conjugate at (j,i), so the imaginary parts cancel. "
                            + "The quadratic form of C − diag(p) at the all-ones vector equals d(1 − p̄) + d(d − 1)v(C); its nonnegativity is the lower bound.")),
                    Paragraph(Text(
                        "For the upper bound, each two-by-two principal minor gives |Cᵢⱼ|² ≤ (1 − pᵢ)(1 − pⱼ). "
                            + "Summing over i ≠ j, the right side equals d(d − 1)(1 − p̄)² minus the sum of (pᵢ − p̄)². "
                            + "Expanding |Cᵢⱼ − t|² then yields, for every real t, the master inequality: "
                            + "the mean of |Cᵢⱼ − t|² over i ≠ j, plus the sum of (pᵢ − p̄)² divided by d(d − 1), is at most (1 − p̄)² − 2t v(C) + t². "
                            + "At t = v(C) it says v(C)² ≤ (1 − p̄)², and 1 − p̄ is nonnegative because it averages the diagonal entries of C − diag(p). "
                            + "The two bounds together imply p̄ ≤ 1.")),
                    Paragraph(Text(
                        "The upper bound is known for Gram matrices of independent unit vectors and p ≥ 0. "
                            + "Zhang, Feng, Sun and Ying (Phys. Rev. A 64, 062103, 2001) bound the mean success probability by one minus the mean modulus of the overlaps, "
                            + "and Feng, Zhang, Duan and Ying (Phys. Rev. A 66, 062313, 2002, equation (14)) by one minus their root mean square. "
                            + "Both are stronger than the real-part form stated here, because v(C) is at most the mean modulus. "
                            + "Zhang, Feng and Ying, arXiv:quant-ph/0410073, Theorem 3, treat mixed states, and Bera, Qureshi, Siddiqui and Pati, arXiv:1503.02990, equation (13), use the 2001 bound for interference. "
                            + "The master inequality at t = 0 contains the root-mean-square form. "
                            + "The form here assumes neither p ≥ 0 nor that C is positive semidefinite."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("upper-edge-rigidity"),
                DeclarationHandle.Create(Module + ".offDiagonalMean_eq_iff"),
                H("Rigidity on the upper edge"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Hypotheses(), Sp, Rightarrow),
                    Seq(Open, V(), Eq, D(1), Minus, PBar(), Sp, Iff, Sp,
                        F.Id("C"), Eq, PBar(), Thin, F.Id("I"), Plus, Open, D(1), Minus, PBar(), Close, Thin, F.Id("J"),
                        Sp, Land, Sp, Forall, Sp, F.Id("i"), Comma, Sp, PEntry(), Eq, PBar(), Close),
                ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Put t = 1 − p̄ in the master inequality. If v(C) = 1 − p̄, its right side is zero, so both nonnegative terms on the left vanish: "
                        + "every off-diagonal entry equals 1 − p̄ and every pᵢ equals p̄. The converse is the direct computation of the off-diagonal mean. "
                        + "Feng, Zhang, Duan and Ying (2002, equations (15) to (18)) give the attainment condition of the root-mean-square bound: for equal priors, equal moduli of all overlaps. "
                        + "The present statement fixes the entries themselves, because v(C) uses real parts, and it also forces every pᵢ to be equal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-optimum"),
                DeclarationHandle.Create(Module + ".half_optimum"),
                H("The balanced optimum and its unique optimizer"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Open, Forall, Sp, F.Id("C"), Comma, Sp, Forall, Sp, F.Id("p"), Comma, Sp, Hypotheses(), Sp, Rightarrow),
                    Seq(MinOf(), Sp, Le, Sp, Half(), Sp, Land, Sp,
                        Open, MinOf(), Eq, Half(), Sp, Iff, Sp, F.Id("C"), Eq, HalfMatrix(), Sp, Land, Sp,
                        Forall, Sp, F.Id("i"), Comma, Sp, PEntry(), Eq, Half(), Close, Close, Sp, Land),
                    Seq(D(0), Sp, Le, Sp, HalfMatrix(), Sp, Land, Sp,
                        Forall, Sp, F.Id("i"), Comma, Sp, Open, HalfMatrix(), Close, Underscore, Grp(F.Id("i"), Sp, F.Id("i")), Eq, D(1), Sp, Land, Sp,
                        D(0), Sp, Le, Sp, HalfMatrix(), Minus, Half(), Thin, F.Id("I")),
                ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The upper bound reads p̄ + v(C) ≤ 1, so the smaller of the two is at most one half. "
                            + "Equality forces p̄ = v(C) = 1/2, and rigidity then leaves the single pair C = (I + J)/2 and pᵢ = 1/2. "
                            + "This pair is admissible because its slack is J/2, a positive multiple of a rank-one projection. "
                            + "Its matrix is positive semidefinite and its vector is nonnegative, "
                            + "so one half is also the maximum, with the same unique optimizer, over positive semidefinite C and p ≥ 0. "
                            + "The three-dimensional example of Feng, Zhang, Duan and Ying (2002) has all overlaps equal to 1/2 and inconclusive probability 1/2; it is the case d = 3 of this optimizer.")),
                    Paragraph(Text(
                        "For a Gram matrix C of unit vectors, the criterion diag(p) ≤ C with p ≥ 0 describes the success probabilities of zero-error identification with an inconclusive outcome "
                            + "(Duan and Guo, Phys. Rev. Lett. 80, 4999, 1998, Theorem 4). That operational reading is cited, not proved here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-stability"),
                DeclarationHandle.Create(Module + ".deviation_le_of_near_edge"),
                H("Stability"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Hypotheses(), Sp, Land, Sp, F.Id("s"), Sp, Le, Sp, D(1), Sp, Land, Sp,
                        F.Id("s"), Minus, Varepsilon, Sp, Le, Sp, PBar(), Sp, Land, Sp,
                        D(1), Minus, F.Id("s"), Minus, Varepsilon, Sp, Le, Sp, V(), Sp, Rightarrow),
                    Seq(OverPairs(), Sum, Underscore, Grp(OffPair()), Sp,
                        Lvert, Sp, Entry(), Minus, Open, D(1), Minus, F.Id("s"), Close, Rvert, Caret, Grp(D(2)), Plus,
                        OverPairs(), Sum, Underscore, Grp(F.Id("i")), Sp, Open, PEntry(), Minus, PBar(), Close, Caret, Grp(D(2)),
                        Sp, Le, Sp, D(4), Open, D(1), Minus, F.Id("s"), Close, Varepsilon, Plus, Varepsilon, Caret, Grp(D(2))),
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Put t = 1 − s ≥ 0 in the master inequality. The hypotheses give 0 ≤ 1 − p̄ ≤ t + ε and v(C) ≥ t − ε, "
                            + "so the right side is at most (t + ε)² − 2t(t − ε) + t² = 4tε + ε². "
                            + "The hypotheses also force ε ≥ 0, since p̄ + v(C) ≤ 1. "
                            + "The condition s ≤ 1 cannot be dropped from this formula: C = I, pᵢ = 1, s = 2 and ε = 1 satisfy the other hypotheses, but the left side is 1 and the right side is −3.")),
                    Paragraph(Text(
                        "For s = 1/2 the hypotheses are p̄ ≥ 1/2 − ε and v(C) ≥ 1/2 − ε, and the bound is 2ε + ε²: "
                            + "a pair that is nearly balanced-optimal is close, in mean square, to the optimizer (I + J)/2. "
                            + "The average runs over i ≠ j. Including the diagonal positions in the distance to the constant 1/2 would add 1/(4d) even at the optimizer itself."))),
                DescribeRole.Theorem))));

    private static Formula V() => new Formula.Apply(F.Id("v"), [F.Id("C")]);
    private static Formula PBar() => Seq(Overline, Grp(F.Id("p")));
    private static Formula PEntry() => Seq(F.Id("p"), Underscore, Grp(F.Id("i")));
    private static Formula Entry() => Seq(F.Id("C"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")));
    private static Formula OffPair() => Seq(F.Id("i"), Sp, Neq, Sp, F.Id("j"));
    private static Formula OverPairs() => Seq(Frac, Grp(D(1)), Grp(F.Id("d"), Open, F.Id("d"), Minus, D(1), Close));
    private static Formula Half() => Seq(Frac, Grp(D(1)), Grp(D(2)));
    private static Formula HalfMatrix() => Seq(Frac, Grp(D(1)), Grp(D(2)), Open, F.Id("I"), Plus, F.Id("J"), Close);
    private static Formula MinOf() => Seq(Min, Open, PBar(), Comma, Sp, V(), Close);
    private static Formula Diag() => new Formula.Apply(Seq(Operatorname, Grp(F.Id("diag"))), [F.Id("p")]);

    private static Formula Hypotheses() => Seq(
        Open, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("C"), Underscore, Grp(F.Id("i"), Sp, F.Id("i")), Eq, D(1), Close,
        Sp, Land, Sp, D(0), Sp, Le, Sp, F.Id("C"), Minus, Diag());
}
