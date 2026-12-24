using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.Dephasing;

internal sealed class MissingCornerPartialTransposeDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.";

    private static readonly LibraryNoteRef VidalTarrach =
        LibraryNoteRef.Create("D5/L/QuantumBounds/vidaltarrach1999robustness");
    private static readonly LibraryNoteRef HuangZhu =
        LibraryNoteRef.Create("D5/L/Resource/huangzhu2007suddendeath");
    private static readonly LibraryNoteRef KrausCirac =
        LibraryNoteRef.Create("D5/L/Resource/krauscirackarnaslewenstein2000separability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The zero pattern of a bipartite pure vector decides whether partial dephasing makes its partial transpose positive.",
        H("Missing Corners and the Partial Transpose of a Dephased Pure State"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dephased-pure-operator"),
                DeclarationHandle.Create(Prefix + "dephasedPure"),
                H("Partial dephasing of a pure vector"),
                StatementSource.FromAuthor(DefinitionFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The array c holds the coefficients of a vector in the product basis indexed by A times B, "
                    + "so its entry at the pair p is c(fst p, snd p). The operator keeps the diagonal of the rank-one "
                    + "matrix of this vector and multiplies every off-diagonal entry by 1 minus t. "
                    + "No normalisation of c is required. The strength t is called η in the Lean source."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("missing-corner-not-ppt"),
                DeclarationHandle.Create(Prefix + "missing_corner_not_ppt"),
                H("A missing corner destroys positivity of the partial transpose"),
                StatementSource.FromAuthor(CornerFormula()),
                AssessedProvenance.FromRepo(KrausCirac),
                Blocks(
                    Paragraph(Text(
                        "The index sets A and B are arbitrary and t is any real number below 1. "
                        + "A missing corner is a zero entry whose row and column both contain a nonzero entry. "
                        + "PartialTranspose exchanges the second indices of a matrix on A times B.")),
                    Paragraph(Text(
                        "Take the principal minor of the partial transpose on the two pairs (i, j) and (k, l). "
                        + "Its first diagonal entry is the squared modulus of c(i, j), which is 0. Its off-diagonal entries "
                        + "are (1 - t) c(i, l) times the conjugate of c(k, j), and the conjugate of that number. "
                        + "The minor therefore equals minus (1 - t) squared times the squared moduli of c(i, l) and c(k, j). "
                        + "It is negative for every t below 1, whatever the value of c(k, l). "
                        + "A positive semidefinite matrix has no negative principal minor. "
                        + "The statement also follows from the kernel lemma for states with positive partial transpose of "
                        + "Kraus, Cirac, Karnas and Lewenstein (arXiv:quant-ph/9912010, Lemma 5), applied to a product basis vector. "
                        + "The lemma is stated there for 2 by N systems, and its proof does not use the dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dephasing-ppt-threshold"),
                DeclarationHandle.Create(Prefix + "exists_ppt_threshold"),
                H("The dephasing threshold and its two extreme values"),
                StatementSource.FromAuthor(ThresholdFormula()),
                AssessedProvenance.FromRepo(HuangZhu, VidalTarrach),
                Blocks(
                    Paragraph(Text(
                        "For finite A and B, the strengths in the unit interval with positive semidefinite partial transpose "
                        + "form a closed interval ending at 1. Its left end is 0 exactly for product vectors and 1 exactly "
                        + "for vectors with a missing corner. Every other vector has a threshold strictly between 0 and 1.")),
                    Paragraph(Text(
                        "Finiteness is needed for the value 1. On the rows n = 0, 1, 2, ... and two columns, let row n be (1/(n+1), 1). "
                        + "No entry is zero, but the minor on rows 0 and n forces the threshold to be at least 1 - 1/(n+1) for every n, "
                        + "so it equals 1.")),
                    Paragraph(Text(
                        "For a vector x, the quadratic form of the partial transpose is (1 - t) a(x) + t d(x). "
                        + "Here d(x) is the sum of the squares of |c(p)| |x(p)| and is nonnegative, and a(x) is the real quadratic form "
                        + "of the partially transposed rank-one matrix. The condition is closed in t and holds at t = 1. "
                        + "If it holds at one strength it holds at every larger strength up to 1, because the form is affine in t and nonnegative at t = 1. "
                        + "The least admissible strength is the threshold.")),
                    Paragraph(Text(
                        "The threshold is 0 exactly when a is nonnegative. For rows i, k and columns j, l, put "
                        + "c(i, l), -c(i, j), c(k, l), -c(k, j) at the pairs (i, j), (i, l), (k, j), (k, l). "
                        + "On this vector the form equals minus twice the squared modulus of "
                        + "c(i, j) c(k, l) - c(i, l) c(k, j). "
                        + "So nonnegativity makes all two by two minors vanish, and c is a product array. "
                        + "Conversely, for a product array the partially transposed rank-one matrix is again "
                        + "positive semidefinite of rank at most one.")),
                    Paragraph(Text(
                        "Suppose that there is no missing corner. An entry of the partially transposed rank-one matrix "
                        + "at (p, q) can be nonzero only if c(p) and c(q) are both nonzero. Hence it is bounded by "
                        + "k(p, q) |c(p)| |c(q)| for a finite nonnegative k(p, q). Let K be the sum of all k(p, q). "
                        + "Then a(x) is at least -K d(x), and the partial transpose is positive semidefinite at t = K / (1 + K), "
                        + "which is less than 1. If there is a missing corner, the preceding theorem excludes every t below 1.")),
                    Paragraph(Text(
                        "For coefficients of equal modulus on a full rectangle with n entries, the least eigenvalue -a1 a2 of the "
                        + "partially transposed normalised pure state gives the threshold x/(1+x) with x = n a1 a2, "
                        + "where a1 and a2 are the two largest Schmidt coefficients. By Eq. (41) of Vidal and Tarrach this is also "
                        + "the separability threshold. The theorem here gives the extreme cases for arbitrary moduli and phases and does not give "
                        + "a closed form in between.")),
                    Paragraph(Text(
                        "For two qubits the criterion for the value 1 is known. Huang and Zhu (Phys. Rev. A 76, 062322, 2007), "
                        + "as reported by Fanchini, Mendonça and Napolitano (arXiv:0810.5739), show that entanglement ends in finite time "
                        + "under independent dephasing exactly when the initial density matrix has no zero on its diagonal. "
                        + "For an entangled pure vector of two qubits a zero coefficient is a missing corner."))),
                DescribeRole.Theorem))));

    private static Formula DefinitionFormula()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var k = F.Id("k");
        var l = F.Id("l");
        var first = Parenthesized(Seq(i, Comma, Sp, j));
        var second = Parenthesized(Seq(k, Comma, Sp, l));
        return Disp(new Formula.Aligned([
            Seq(Apply("dephasedPure", F.Id("c"), F.Id("t")), Parenthesized(Seq(first, Comma, Sp, second)), Eq,
                Parenthesized(Seq(D(1), Minus, F.Id("t"))), Sp, Coefficient(i, j), Sp, Overline, Grp(Coefficient(k, l)),
                Plus, F.Id("t"), Sp, Apply("diagonal", F.Id("w")), Parenthesized(Seq(first, Comma, Sp, second)), Comma),
            Seq(F.Id("w"), first, Eq, new Formula.Power(new Formula.Absolute(Coefficient(i, j)), D(2))),
        ]));
    }

    private static Formula CornerFormula()
    {
        var c = F.Id("c");
        var t = F.Id("t");
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, c, Colon, F.Id("A"), Sp, Times, Sp, F.Id("B"), Sp, To, Sp, Complexes(), Comma, Sp,
                Forall, Sp, t, Sp, InMacro, Sp, Reals(), Comma, Sp,
                Forall, Sp, F.Id("i"), Comma, F.Id("k"), Sp, InMacro, Sp, F.Id("A"), Comma, Sp,
                Forall, Sp, F.Id("j"), Comma, F.Id("l"), Sp, InMacro, Sp, F.Id("B"), Comma),
            Seq(t, Sp, Lt, Sp, D(1), Sp, Land, Sp, Corner(), Sp, Rightarrow, Sp,
                Neg, Sp, Positive(c, t)),
        ]));
    }

    private static Formula ThresholdFormula()
    {
        var c = F.Id("c");
        var t = F.Id("t");
        var s = F.Id("s");
        var interval = Seq(OpenBracket, D(0), Comma, Sp, D(1), CloseBracket);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, c, Colon, F.Id("A"), Sp, Times, Sp, F.Id("B"), Sp, To, Sp, Complexes(), Comma, Sp,
                Exists, Sp, s, Sp, InMacro, Sp, interval, Comma),
            Seq(Parenthesized(Seq(Forall, Sp, t, Sp, InMacro, Sp, interval, Comma, Sp,
                Positive(c, t), Sp, Leftrightarrow, Sp, s, Sp, Le, Sp, t)), Sp, Land),
            Seq(Parenthesized(Seq(s, Eq, D(0), Sp, Leftrightarrow, Sp,
                Exists, Sp, F.Id("x"), Colon, F.Id("A"), Sp, To, Sp, Complexes(), Comma, Sp,
                Exists, Sp, F.Id("y"), Colon, F.Id("B"), Sp, To, Sp, Complexes(), Comma, Sp,
                Forall, Sp, F.Id("i"), Comma, F.Id("j"), Comma, Sp,
                Coefficient(F.Id("i"), F.Id("j")), Eq, new Formula.Apply(F.Id("x"), [F.Id("i")]),
                Sp, new Formula.Apply(F.Id("y"), [F.Id("j")]))), Sp, Land),
            Parenthesized(Seq(s, Eq, D(1), Sp, Leftrightarrow, Sp,
                Exists, Sp, F.Id("i"), Comma, F.Id("k"), Comma, F.Id("j"), Comma, F.Id("l"), Comma, Sp, Corner())),
        ]));
    }

    private static Formula Corner() => Seq(
        Coefficient(F.Id("i"), F.Id("j")), Eq, D(0), Sp, Land, Sp,
        Coefficient(F.Id("i"), F.Id("l")), Sp, Neq, Sp, D(0), Sp, Land, Sp,
        Coefficient(F.Id("k"), F.Id("j")), Sp, Neq, Sp, D(0));

    private static Formula Positive(Formula c, Formula t) =>
        Apply("PosSemidef", Apply("partialTranspose", Apply("dephasedPure", c, t)));

    private static Formula Coefficient(Formula row, Formula column) =>
        new Formula.Apply(F.Id("c"), [row, column]);

    private static Formula Complexes() => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
