using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class BarryConjecture27Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/BarryConjecture27.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barry2021partialsumsriordan");
    private static readonly Formula N = F.Id("N");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula j = F.Id("j");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula r = F.Id("r");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Ints = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula One = D(1);
    private static readonly Formula Zero = D(0);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Barry's production gives the conjectured rising-product row polynomials.",
        H("Barry's Conjecture 27 on Riordan row polynomials"),
        Blocks(
            Paragraph(Text("Section 8 of Barry's arXiv:2108.13537v1 uses zero-based "
                + "indices. Fin(N) contains 0 through N−1. All matrix entries are integers "
                + "and all row polynomials belong to the integer polynomial ring. C embeds "
                + "integers as constants, val is the natural index of a finite index, and "
                + "ite selects its second or third argument according to its first argument.")),
            Node("pascal", "Finite Pascal matrix", "pascal",
                EntryDefinition("pascal", Call("choose", Call("val", i), Call("val", j))),
                "The entry in row i and column j is the binomial coefficient, including zero when j exceeds i.",
                DescribeRole.Definition, true),
            Node("signed-pascal", "Signed Pascal matrix", "signedPascal",
                EntryDefinition("signedPascal", Multiply(Pow(Par(Sub(Zero, One)),
                    Sub(Call("val", i), Call("val", j))),
                    Call("choose", Call("val", i), Call("val", j)))),
                "The exponent uses natural subtraction. Above the diagonal the binomial coefficient vanishes.",
                DescribeRole.Definition),
            Node("first-row-update", "Off-diagonal first row", "firstRowUpdate",
                EntryDefinition("firstRowUpdate",
                    Call("ite", And(Eq(Call("val", i), Zero), Ne(Call("val", j), Zero)), One, Zero)),
                "The update has square zero because its nonzero entries have row zero and nonzero column.",
                DescribeRole.Definition),
            Node("first-row-ones", "Source tilde-Sigma", "firstRowOnes",
                MatrixDefinition("firstRowOnes", Add(One, Call("firstRowUpdate", N))),
                "This is the identity plus the off-diagonal first-row update. For N>0 its first row consists of ones.",
                DescribeRole.Definition, true),
            Node("source-block", "Principal block of the source product", "sourceBlock",
                MatrixDefinition("sourceBlock", Multiply(Call("pascal", N), Call("firstRowOnes", N))),
                "The finite product implements Pascal multiplied on the right by tilde-Sigma. "
                    + "Pascal has finite row support, so principal truncation preserves the product entries.",
                DescribeRole.Definition, true),
            Node("source-block-inverse", "Inverse of the source block", "sourceBlock_inverse",
                Disp(Seq(Bound("N", Nat), Eq(Inv(Call("sourceBlock", N)),
                    Multiply(Par(Sub(One, Call("firstRowUpdate", N))), Call("signedPascal", N))))),
                "The product of Pascal and signed Pascal is the identity by the alternating binomial convolution. "
                    + "Square-zero cancellation gives the inverse of tilde-Sigma. Multiplying the two right inverses in reverse order proves the displayed inverse in every dimension.",
                DescribeRole.Theorem),
            Node("row-polynomial", "Finite row as a polynomial", "rowPolynomial",
                Disp(Seq(Bound("N", Nat), Bound("r", Seq(Call("Fin", N), Sp, To, Sp, Ints)),
                    Eq(Call("rowPolynomial", r), Indexed(Sum, i, Call("Fin", N),
                        Multiply(Call("C", Call("r", i)), Pow(X, Call("val", i))))))),
                "Column k contributes to the coefficient of X to the kth power.",
                DescribeRole.Definition),
            Node("row-polynomial-coeff", "Coefficient and zero padding", "rowPolynomial_coeff",
                Disp(Seq(Bound("N", Nat), Bound("r", Seq(Call("Fin", N), Sp, To, Sp, Ints)),
                    Bound("k", Nat), Eq(Call("coeff", Call("rowPolynomial", r), k),
                        Call("ite", Lt(k, N), Call("r", Call("index", k, N)), Zero)))),
                "The index(k,N) is the finite index of k in the branch k<N. Outside that branch the coefficient is zero.",
                DescribeRole.Theorem),
            Node("inverse-row", "Collected row from the actual inverse", "inverseRow",
                Disp(Seq(Bound("r", Nat), Eq(Call("inverseRow", r),
                    Call("rowPolynomial", Call("row", Inv(Call("sourceBlock", Add(r, One))), Zero))))),
                "Array A in the source collects row zero of the inverse of the (r+1)-square source block.",
                DescribeRole.Definition, true),
            Node("inverse-row-formula", "Polynomial of a collected inverse row", "inverseRow_formula",
                Disp(Seq(Bound("r", Nat), Eq(Call("inverseRow", r),
                    Sub(One, Range(Sum, j, r, Pow(Par(Sub(X, One)), Add(j, One))))))),
                "The signed Pascal row indexed by j is the binomial expansion of (X−1)^j. "
                    + "Row zero of the update inverse weights the zero row by one and each positive row by minus one.",
                DescribeRole.Theorem),
            Node("production-entry", "Production matrix after deleting row zero", "production",
                Disp(Seq(Bound("i", Nat), Bound("k", Nat), Eq(Call("production", i, k),
                    Call("ite", Lt(k, Add(i, D(2))),
                        Call("entry", Inv(Call("sourceBlock", Add(i, D(2)))), Zero,
                            Call("index", k, Add(i, D(2)))), Zero)))),
                "Row i of the production matrix is the collected inverse row i+1, padded beyond column i+1.",
                DescribeRole.Definition, true),
            Node("production-operator", "Linear extension of production", "productionOp",
                Disp(Eq(F.Id("productionOp"), Call("lsum",
                    Seq(i, Sp, Mapsto, Sp, Call("smulRight", F.Id("id"),
                        Call("inverseRow", Add(i, One))))))),
                "Polynomial.lsum extends the map from monomials with integer coefficients linearly. "
                    + "The map smulRight(id,inverseRow(i+1)) sends an integer coefficient to its scalar multiple of the corresponding inverse row.",
                DescribeRole.Definition),
            Node("generated-array", "Unit row and right multiplication", "generatedRow",
                GeneratedRecurrence(),
                "The generated array begins with the unit row. Each new row is the previous row times "
                    + "the production matrix on the right. Row i of the production matrix vanishes beyond "
                    + "column i+1, so generated row n vanishes beyond column n.",
                DescribeRole.Definition, true),
            Node("generated-rows", "Generated row polynomials", "rowSum",
                Disp(Seq(Bound("n", Nat), Eq(Call("rowSum", n),
                    Call("rowPolynomial", Seq(k, Sp, InMacro, Sp, Call("Fin", Add(n, One)),
                        Sp, Mapsto, Sp, Call("generatedRow", n, Call("val", k))))))),
                "The coefficient recursion agrees in every column with iteration of productionOp "
                    + "from one. The degree bound on that iterate identifies the finite row polynomial "
                    + "with the entire iterate.",
                DescribeRole.Definition, true),
            Node("conjecture-twenty-seven", "Conjecture 27", "conjecture27",
                Disp(Seq(Bound("n", Nat), Eq(Call("rowSum", n),
                    Add(One, Multiply(Par(Sub(One, X)),
                        Range(Sum, i, n, Range(Prod, j, i,
                            Par(Add(Sub(One, X), Call("C", j)))))))))),
                "Write T for productionOp. Differences of successive inverse-row polynomials give "
                    + "T((1−X)f)=(1−X)^2 f(X−1) by linearity. The rising Pochhammer recurrence under X↦X−1, together with T(1)=1+(1−X), "
                    + "gives the formula by induction. The empty sum at n=0 gives one. The rising product "
                    + "agrees with the source's displayed degree-three polynomial.",
                DescribeRole.Theorem, false, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barry-2021-riordan-production-row-polynomials"), ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role, bool source = false, OpenProblemResolutionClaim? claim = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula),
            source ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, claim);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Bound(string name, Formula type) =>
        Seq(Forall, Sp, F.Id(name), Colon, Sp, type, Comma, Sp);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Pow(Formula f, Formula e) => new Formula.Power(f, e);
    private static Formula Inv(Formula f) => Pow(Par(f), Sub(Zero, One));
    private static Formula Sub(Formula l, Formula h) => Subtract(l, h);
    private static Formula Eq(Formula l, Formula h) => Equal(l, h);
    private static Formula Ne(Formula l, Formula h) => NotEqual(l, h);
    private static Formula Lt(Formula l, Formula h) =>
        new Formula.Relation(l, FormulaRelationOperator.LessThan, h);
    private static Formula And(Formula l, Formula h) => Seq(Par(l), Sp, Land, Sp, Par(h));
    private static Formula Indexed(Formula op, Formula index, Formula set, Formula term) =>
        Seq(new Formula.Subscript(op, Seq(index, Sp, InMacro, Sp, set)), Sp, Par(term));
    private static Formula Range(Formula op, Formula index, Formula limit, Formula term) =>
        Seq(new Formula.Subscript(op, Seq(Zero, Sp, Le, Sp, Lt(index, limit))), Sp, Par(term));
    private static Formula MatrixDefinition(string name, Formula body) =>
        Disp(Seq(Bound("N", Nat), Eq(Call(name, N), body)));
    private static Formula EntryDefinition(string name, Formula body) =>
        Disp(Seq(Bound("N", Nat), Bound("i", Call("Fin", N)), Bound("j", Call("Fin", N)),
            Eq(Call(name, N, i, j), body)));
    private static Formula GeneratedRecurrence() => Disp(And(
        Seq(Bound("k", Nat), Eq(Call("generatedRow", Zero, k),
            Call("ite", Eq(k, Zero), One, Zero))),
        Seq(Bound("n", Nat), Bound("k", Nat), Eq(Call("generatedRow", Add(n, One), k),
            Range(Sum, i, Add(n, One), Multiply(Call("generatedRow", n, i), Call("production", i, k)))))));
}
