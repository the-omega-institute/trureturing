using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class RankTwoGramPermanentFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/PureState/RankTwoGramPermanentFour.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/hedenmalm2026exponential");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Gram matrix of four unit vectors in a two-dimensional complex space has permanent at least 8/3, with equality exactly when the Bloch vectors form a regular tetrahedron.",
        H("Least permanent of a rank-two complex correlation matrix of order four"),
        Blocks(
            Node("bloch", "bloch", "Bloch vector", BlochFormula(),
                "For u in the two-dimensional complex Euclidean space, b(u) is the real vector of the expectation values of the three Pauli matrices. "
                    + "The definition does not assume that u is a unit vector; for unit vectors b(u) has length one.",
                AssessedProvenance.FromRepo(), DescribeRole.Definition),
            Node("three", "permanent_gram_three", "Three unit vectors", ThreeFormula(),
                "Here G(u) is the Gram matrix with entries the inner products of u i and u j. "
                    + "For three unit vectors the permanent is determined by the length of the sum of the Bloch vectors, so its least value 3/2 occurs exactly when they sum to zero. "
                    + "The permanent is the sum of 1, the three squared overlaps, and the two oriented triangle products. "
                    + "Writing the rank-one projector of a unit vector through its Bloch vector, each squared overlap is (1 + x)/2 with x the inner product of the two Bloch vectors, "
                    + "and the two triangle products add up to (1 + x + y + z)/2, with x, y and z the three inner products. "
                    + "The minimum for three vectors is a theorem of Hedenmalm and Xie.",
                AssessedProvenance.FromLiterature(Source), DescribeRole.Theorem),
            Node("four", "permanent_gram_four", "Four unit vectors", FourFormula(),
                "The permanent of the Gram matrix of four unit vectors is a polynomial in the inner products of the Bloch vectors: a multiple of 1 + S/3 + T/15, "
                    + "where S is the sum over the six pairs and T the sum over the three perfect matchings of the products of the two inner products. In particular the permanent is real. "
                    + "Sort the twenty-four permutations by cycle type. Transpositions and double transpositions give squared overlaps and their products. "
                    + "A three-cycle and its inverse give half of one plus the three inner products. "
                    + "A four-cycle through i, j, k, l and its inverse give a quarter of 1 + S + (ij)(kl) - (ik)(jl) + (il)(jk), where (ij) is the inner product of the Bloch vectors of u i and u j. "
                    + "The three pairs of inverse four-cycles together contribute (3 + 3S + T)/4, and adding all types gives the formula.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem),
            Node("ge", "permanent_gram_four_ge", "Lower bound and equality case", BoundFormula(),
                "Let s be the sum of the four Bloch vectors. For each perfect matching ij | kl let m be the sum and d the difference of its two inner products, and let v be the signed sum with the signs of i, j positive and those of k, l negative. "
                    + "Since the Bloch vectors have length one, the inner product of s and v is 2d, so the Cauchy-Schwarz inequality gives 4d^2 at most |s|^2 |v|^2. "
                    + "The squared lengths of s and of the three signed sums add up to 16. Expressing T through the sums m and differences d, "
                    + "the normalised permanent minus the quadratic polynomial in |s|^2 is a positive multiple of the squared differences of the three numbers m plus the three Cauchy-Schwarz defects, hence nonnegative. "
                    + "If the permanent equals 8/3, then s is zero, every d vanishes and the three numbers m agree, so all six inner products are -1/3 and all squared overlaps are 1/3. "
                    + "Conversely these values give 8/3. Equal squared overlaps 1/3 mean that the Bloch vectors are the vertices of a regular tetrahedron. "
                    + "The unit-length hypothesis cannot be dropped here or in the two formulas above: for the zero family every Gram entry and every Bloch vector is zero, so the permanent is 0, while the formulas would give 1/4 and 5/16 and the bound 8/3.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem),
            Node("least", "isLeast_permanent_gram_four", "The bound is attained", LeastFormula(),
                "The bound is sharp. The vector (1, 0) together with the three vectors whose first coordinate is the square root of 1/3 and whose second coordinate is the square root of 1/3 times 1 + i times a cube root of unity "
                    + "has all six squared overlaps equal to 1/3, so the equality case of the lower bound applies.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string selector, string title, Formula formula,
        string prose, AssessedProvenance provenance, DescribeRole role) => Describe.Lean(
            DescribeId.Create("rank-two-gram-permanent-" + id),
            DeclarationHandle.Create(Prefix + selector), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Sub(Formula x, Formula i) => new Formula.Subscript(x, i);
    private static Formula Sq(Formula x) => new Formula.Power(x, D(2));
    private static Formula Over(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula Norm(Formula x) => new Formula.Norm(x);
    private static Formula U(Formula i) => Sub(F.Id("u"), i);
    private static Formula B(Formula i) => Call("b", U(i));
    private static Formula Dt(byte i, byte j) =>
        Sub(Seq(Langle, Sp, B(D(i)), Comma, Sp, B(D(j)), Sp, Rangle), Seq(Mathbb, Grp(F.Id("R"))));
    private static Formula Ov(Formula i, Formula j) =>
        Sub(Seq(Langle, Sp, U(i), Comma, Sp, U(j), Sp, Rangle), Seq(Mathbb, Grp(F.Id("C"))));
    private static Formula Space => new Formula.Power(Seq(Mathbb, Grp(F.Id("C"))), D(2));
    private static Formula Per => Call("per", Call("G", F.Id("u")));
    private static Formula SumSq =>
        Sq(Norm(Seq(Sub(Sum, F.Id("i")), Sp, B(F.Id("i")))));

    private static Formula Units(byte n) => Seq(
        Forall, Sp, F.Id("u"), Colon, Sp, Call("Fin", D(n)), Sp, To, Sp, Space, Comma, Sp, UnitLength);

    private static Formula UnitLength => Seq(
        Open, Forall, Sp, F.Id("i"), Comma, Sp, Norm(U(F.Id("i"))), Eq, D(1), Close);

    private static Formula BlochFormula()
    {
        var u = F.Id("u");
        var z = Seq(Overline, Grp(Sub(u, D(0))), Sp, Sub(u, D(1)));
        return Disp(Seq(Forall, Sp, u, Sp, InMacro, Sp, Space, Comma, Sp, Call("b", u), Eq,
            Open, D(2), Sp, Call("Re", z), Comma, Sp, D(2), Sp, Call("Im", z), Comma, Sp,
            Sq(new Formula.Absolute(Sub(u, D(0)))), Minus, Sq(new Formula.Absolute(Sub(u, D(1)))), Close));
    }

    private static Formula ThreeFormula() => Disp(Seq(Units(3), Sp, Rightarrow, Sp,
        Over(Per, D(6)), Eq, Over(D(1), D(4)), Plus, Over(SumSq, D(1, 2))));

    private static Formula FourFormula() => Disp(new Formula.Aligned([
        Seq(Units(4), Sp, Rightarrow),
        Seq(Over(Per, D(2, 4)), Eq, Over(D(5), D(1, 6)), Open, D(1)),
        Seq(Plus, Over(D(1), D(3)), Open, Dt(0, 1), Plus, Dt(0, 2), Plus, Dt(0, 3), Plus,
            Dt(1, 2), Plus, Dt(1, 3), Plus, Dt(2, 3), Close),
        Seq(Plus, Over(D(1), D(1, 5)), Open, Dt(0, 1), Dt(2, 3), Plus, Dt(0, 2), Dt(1, 3), Plus,
            Dt(0, 3), Dt(1, 2), Close, Close),
    ]));

    private static Formula BoundFormula()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        return Disp(new Formula.Aligned([
            Seq(Units(4), Sp, Rightarrow),
            Seq(Call("Im", Per), Eq, D(0), Sp, Land, Sp, Over(D(8), D(3)), Sp, Le, Sp, Call("Re", Per), Sp, Land),
            Seq(Over(D(1), D(9)), Plus, Over(SumSq, D(3, 6)), Plus,
                Over(Sq(Seq(Open, SumSq, Close)), D(5, 7, 6)), Sp, Le, Sp, Over(Call("Re", Per), D(2, 4)), Sp, Land),
            Seq(Open, Call("Re", Per), Eq, Over(D(8), D(3)), Sp, Leftrightarrow, Sp,
                Forall, Sp, i, Comma, Sp, j, Comma, Sp, i, Sp, Neq, Sp, j, Sp, Rightarrow, Sp,
                Sq(new Formula.Absolute(Ov(i, j))), Eq, Over(D(1), D(3)), Close),
        ]));
    }

    private static Formula LeastFormula()
    {
        var r = F.Id("r");
        return Disp(Seq(Call("IsLeast", Seq(
            OpenBrace, r, Colon, Sp, Mathbb, Grp(F.Id("R")), Sp, Mid, Sp,
            Exists, Sp, F.Id("u"), Colon, Sp, Call("Fin", D(4)), Sp, To, Sp, Space, Comma, Sp,
            UnitLength, Sp, Land, Sp, Per, Eq, r, CloseBrace), Over(D(8), D(3)))));
    }
}
