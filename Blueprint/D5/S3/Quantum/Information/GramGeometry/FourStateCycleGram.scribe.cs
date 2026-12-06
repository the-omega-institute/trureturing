using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class FourStateCycleGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.";
    private static readonly LibraryNoteRef CycleSource =
        LibraryNoteRef.Create("D5/L/HilbertOperators/chien2013projective");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four unit states with orthogonal opposite pairs have a single cycle phase. The positive overlap moduli determine its feasible arc and the least complex dimension at each phase.",
        H("Phase and dimension of a four-state Gram cycle"),
        Blocks(
            Definition("cycleGram", "The paired Gram matrix",
                "Number the states 0, 1, 2, 3 in paired order. Both diagonal blocks are the identity of size two. The upper-right block has rows (a, d conjugate(z)) and (b, c). The lower-left block is its adjoint. The cycle runs from 0 through 2, 1 and 3 back to 0."),
            Definition("cycleProduct", "The oriented Bargmann product",
                "Multiply G(0,2), G(2,1), G(1,3), and G(3,0) in the directed cycle. In the paired Gram matrix the product is abcdz. Reversing the cycle conjugates the product."),
            Node("phaseThreshold", "The closed-form phase threshold", ThresholdFormula(),
                "The numerator is the product of the two residual diagonals minus the squares of ad and bc. The four positive moduli make the denominator positive.", DescribeRole.Definition),
            Node("phase_feasible_iff", "Feasibility at a fixed phase",
                IffOf(Psd(G()), ColumnBounds(LeqOf(Call("Re", V("z")), Threshold()))),
                "Fix positive real a, b, c, d and a unit complex z. The identity block reduces the test to the Hermitian Schur complement. Its diagonal is x, y and its upper off-diagonal is −w, where x = 1 − a² − b², y = 1 − c² − d², and w = ad conjugate(z) + bc. Positivity is equivalent to x ≥ 0, y ≥ 0, and xy ≥ |w|². Expanding |w|² gives (ad)² + (bc)² + 2abcd Re(z)."),
            Node("phase_exists_iff", "Existence with the phase free",
                IffOf(Seq(Exists, Sp, V("z"), Comma, Sp, Par(Conj(
                    Equal(new Formula.Norm(V("z")), Num(1)), Psd(G())))),
                    ColumnBounds(LeqOf(Sq(Par(Subtract(Product("a", "d"), Product("b", "c")))),
                        Multiply(V("x"), V("y"))))),
                "For positive real a, b, c, d, the squared off-diagonal is smallest at phase −1, where it equals (ad − bc)². The two column bounds and this minimum give the full existence test."),
            Node("phase_ranges", "All phase intervals and endpoints", RangeFormula(),
                "Under the two column bounds, a threshold below −1 gives an empty set. At −1 there is one phase. For a threshold strictly between −1 and 1, the feasible points have absolute principal argument at least arccos of the threshold and form the closed arc containing −1. At 1 and above the entire unit circle is feasible. This angular description uses the monotonicity of cosine on [0, π]."),
            Node("rank_cases", "Ranks four, three, and two",
                Seq(
                    Par(IffOf(Equal(Rank(G()), Num(4)), Less(Sq(new Formula.Norm(V("w"))), Product("x", "y")))), Sp, Land, Sp,
                    Par(IffOf(Equal(Rank(G()), Num(3)), Conj(Equal(Sq(new Formula.Norm(V("w"))),
                        Product("x", "y")), Par(Seq(Less(Num(0), V("x")), Sp, Lor, Sp, Less(Num(0), V("y"))))))), Sp, Land, Sp,
                    Par(IffOf(Equal(Rank(G()), Num(2)), Conj(Equal(V("x"), Num(0)), Equal(V("y"), Num(0)))))),
                "On the feasible set an invertible triangular congruence eliminates the cross block. This gives two dimensions from the identity and the remaining rank from the Schur complement. The residual determinant and trace distinguish its two positive eigenvalues, its single positive eigenvalue, and the zero matrix."),
            Node("rank_two_iff", "The rank-two boundary",
                IffOf(Equal(Rank(G()), Num(2)), Conj(Equal(V("a"), V("c")), Conj(Equal(V("b"), V("d")),
                    Conj(Equal(Add(Sq(V("a")), Sq(V("b"))), Num(1)), Equal(V("z"), MinusOne()))))),
                "For positive moduli at a feasible unit phase, both residual diagonals vanish at rank two. The off-diagonal then vanishes, forcing ad = bc and z = −1. The two column norms give a = c and b = d."),
            Node("normal_realization_iff", "The least dimension of the normal Gram",
                IffOf(Call("NormalRealization", G(), V("n")), Conj(Psd(G()), LeqOf(Rank(G()), V("n")))),
                "NormalRealization means that four unit vectors in complex dimension n have exactly the indicated Gram. A Gram factor has the rank of its column span. For sufficiency take a positive semidefinite factor, write its columns in orthonormal coordinates of that span, and pad by zero coordinates to reach n."),
            Node("cycle_realization_iff", "Realization of the prescribed overlaps and phase",
                IffOf(Call("CycleRealization", V("a"), V("b"), V("c"), V("d"), V("z"), V("n")),
                    Conj(Par(ColumnBounds(LeqOf(Call("Re", V("z")), Threshold()))),
                        LeqOf(Rank(G()), V("n")))),
                "CycleRealization prescribes unit vectors, the two orthogonal opposite pairs, the four positive moduli in directed order, and the product abcdz. Rephase the first three directed edges to their positive moduli along the path from 0 to 3. The closing overlap becomes dz and its conjugate occupies entry (0,3). The rank of this normal Gram is the exact least dimension."),
            Node("equal_modulus_iff", "Equal adjacent moduli",
                IffOf(Psd(EqualGram(V("z"))),
                    LeqOf(Multiply(Sq(V("r")), Par(Add(Num(2), new Formula.Norm(Add(Num(1), V("z")))))), Num(1))),
                "For r > 0 and a unit phase the residual diagonals coincide. Taking the nonnegative square root of the determinant bound gives the norm condition. Reff, Spectral Properties of Complex Unit Gain Graphs, Theorem 5.1, arXiv:1110.4554, supplies the equal-weight spectral antecedent. Scaling the gain adjacency by r and adding the identity gives this equal-modulus Gram."),
            Node("equal_modulus_angle_iff", "Equal moduli in angle coordinates",
                IffOf(Psd(EqualGram(Call("exp", Multiply(V("i"), Theta)))),
                    LeqOf(Multiply(Sq(V("r")), Par(Add(Num(2), Multiply(Num(2),
                        new Formula.Absolute(Call("cos", new Formula.Fraction(Theta, Num(2)))))))), Num(1))),
                "Writing z = exp(iθ) changes |1 + z| to 2|cos(θ/2)| by the double-angle identity."),
            Node("lower_degree_ambiguity", "Strictly positive definite Grams with identical lower-degree data",
                Seq(Call("PosDef", V("G")), Sp, Land, Sp, Call("PosDef", V("H")), Sp, Land, Sp,
                    Call("PairAgreement", V("G"), V("H")), Sp, Land, Sp,
                    Call("TripleAgreement", V("G"), V("H")), Sp, Land, Sp,
                    Par(IffOf(Equal(Call("cycleProduct", V("G")), Call("cycleProduct", V("H"))),
                        Equal(V("z"), V("w"))))),
                "For 0 < r < 1/2 take G and H with the same modulus r and any two unit phases z and w. Both matrices are strictly positive definite. Every pair probability agrees. A triple on distinct vertices contains a zero opposite overlap, and repeated vertices give a diagonal or a squared modulus. The oriented products are r⁴z and r⁴w. In particular, r = 1/3 and phases 1 and −1 give products 1/81 and −1/81. Chien and Waldron's Example 2.5 gives the cycle ambiguity. The weighted phase threshold and its complete rank boundary are the results developed here.",
                acknowledgements: [CycleSource]))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("four-cycle-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(CycleSource), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem, params LibraryNoteRef[] acknowledgements) =>
        Describe.Lean(DescribeId.Create("four-cycle-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(acknowledgements), Blocks(Paragraph(Text(prose))), role);

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
    private static Formula G() => Call("G", V("a"), V("b"), V("c"), V("d"), V("z"));
    private static Formula EqualGram(Formula z) => Call("G", V("r"), V("r"), V("r"), V("r"), z);
    private static Formula Threshold() => Call("T", V("a"), V("b"), V("c"), V("d"));
    private static Formula Psd(Formula x) => Call("PosSemidef", x);
    private static Formula Rank(Formula x) => Call("rank", x);
    private static Formula Product(string x, string y) => Multiply(V(x), V(y));
    private static Formula Sq(Formula x) => new Formula.Power(x, Num(2));
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula MinusOne() => Seq(Minus, Num(1));
    private static Formula LeqOf(Formula x, Formula y) => Seq(x, Sp, Le, Sp, y);
    private static Formula Less(Formula x, Formula y) => Seq(x, Sp, Lt, Sp, y);
    private static Formula Conj(Formula x, Formula y) => Seq(x, Sp, Land, Sp, y);
    private static Formula IffOf(Formula x, Formula y) => Seq(x, Sp, Leftrightarrow, Sp, y);
    private static Formula Imp(Formula x, Formula y) => Seq(x, Sp, Rightarrow, Sp, y);
    private static Formula ColumnBounds(Formula last) =>
        Conj(LeqOf(Add(Sq(V("a")), Sq(V("b"))), Num(1)),
            Conj(LeqOf(Add(Sq(V("c")), Sq(V("d"))), Num(1)), last));

    private static Formula ThresholdFormula() =>
        Equal(Threshold(), new Formula.Fraction(
            Subtract(Subtract(Product("x", "y"), Sq(Par(Product("a", "d")))),
                Sq(Par(Product("b", "c")))),
            Multiply(Num(2), Multiply(Product("a", "b"), Product("c", "d")))));

    private static Formula RangeFormula()
    {
        Formula t = Threshold(), z = V("z"), p = Psd(G()), minusOne = MinusOne();
        return Seq(
            Par(Imp(Less(t, minusOne), Seq(Neg, p))), Sp, Land, Sp,
            Par(Imp(Equal(t, minusOne), Par(IffOf(p, Equal(z, minusOne))))), Sp, Land, Sp,
            Par(Imp(Conj(Less(minusOne, t), Less(t, Num(1))), Par(IffOf(p,
                LeqOf(Call("arccos", t), new Formula.Absolute(Call("arg", z))))))), Sp, Land, Sp,
            Par(Imp(LeqOf(Num(1), t), p)));
    }
}
