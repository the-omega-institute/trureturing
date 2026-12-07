using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class LaplacianLazinessDoubleStarRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/mohan2026laziness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected and co-connected graph on nineteen vertices beats the double star.",
        H("The double-star maximum fails"),
        Blocks(
            Paragraph(Text("The graph is simple and unweighted. Its Laplacian is D-A, and laziness is the trace of the sum of Hadamard squares of the orthogonal projectors onto the distinct Laplacian eigenspaces.")),
            Def("laziness", LazinessFormula(),
                "Section 1 defines laziness as the unnormalized trace of the sum of Hadamard squares of the Laplacian eigenspace projectors. The summation runs over the image of the indexed Laplacian eigenvalues, so each distinct eigenvalue occurs once."),
            Def("doubleStar", DoubleStarFormula(),
                "For n at least four, the vertices below n-3 are leaves of the centre n-3. The centres n-3 and n-2 are adjacent. The remaining vertex n-1 is the single leaf of the centre n-2. The relation is symmetrized and made irreflexive."),
            Def("claim", ClaimFormula(),
                "Mohan, Tamon, Xu and Zhan, arXiv:2608.20739v1, Section 8(i), asks whether DS(n-3,1) is the laziest connected graph on n vertices whose complement is connected. The displayed predicate keeps every quantifier, the two connectivity hypotheses, the Laplacian measure, and the non-strict comparison."),
            CertificateDeclaration("polynomial", "Integer polynomial evaluation", PolynomialFormula(), DescribeRole.Definition,
                "For every ring R, natural d, integer coefficient function c on Fin d and x in R, evaluate the ascending coefficients after casting them into R."),
            CertificateDeclaration("pairPolynomial", "Polynomial on eigenvalue pairs", PairPolynomialFormula(), DescribeRole.Definition,
                "For every commutative ring R, natural d, integer matrix K on Fin d and x,y in R, evaluate the two-variable polynomial with coefficients cast into R."),
            CertificateDeclaration("momentSum", "Diagonal matrix moments", MomentFormula(), DescribeRole.Definition,
                "For every commutative ring R, natural n,d, matrix A on Fin n over R and integer matrix K on Fin d, contract the cast coefficients with the two diagonal power entries at each vertex."),
            CertificateDeclaration("matrix_pow_eq_table", "Matrix power table verification", PowerTableFormula(), DescribeRole.Theorem,
                "For every natural n,d, integer square matrix L of dimension n and table T indexed by Fin(d+1), the identity row and successive products certify each power of L with exponent less than d+1."),
            CertificateDeclaration("laziness_of_integer_certificate", "Exact Laplacian trace certificate", CertificateFormula(), DescribeRole.Theorem,
                "For all natural n,d,e,b,w, take a simple graph G on Fin n with decidable adjacency, its integer Laplacian L, an integer matrix K on Fin d, integer coefficient functions q,B,W on Fin e, Fin b, Fin w, and integer scale s and moment m. The two real polynomial identities enforce a scaled equality indicator on the roots of the annihilator. The exact integer moment contraction gives the scaled laziness, including whole repeated eigenspaces. Both refutations consume this certificate."),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("A strict nineteen-vertex counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(F.Id("claim"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The witness has fourteen twin vertices 0 through 13 and vertices a=14, c=15, u=16, v=17 and w=18. Every twin is adjacent to a and c. The other edges are ac, au, cu, uv and cw. Both the graph and its complement are connected. The integer polynomial calculation gives 47862967811734962/2972595206392903 for the witness and 6685885/415568 for DS(16,1), with positive difference 44011374218449901/3421926439696082864. The polynomial on pairs of eigenvalues equals its scale on the diagonal and vanishes on unequal pairs. Applying it to diagonal entries of Laplacian powers includes every cross term inside repeated eigenspaces."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mohan-tamon-xu-zhan-laplacian-laziness-double-star"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Graph(Formula n) => Call("SimpleGraph", Fin(n));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Parenthesized(Formula a) => Seq(Open, a, Close);

    private static Formula LazinessFormula()
    {
        Formula n = F.Id("n"), g = F.Id("G"), t = F.Id("t");
        Formula lap = Call("lapMatrix", g, Real());
        Formula entry = Call("lapIdempotent", g, t);
        Formula sum = Call("trace", Seq(Sum, Underscore,
            Grp(Seq(t, InMacro, Call("distinctEigenvalues", lap))), Sp, entry, Circ, entry));
        return All("n", Nat(), All("G", Graph(n), Seq(OpenBracket,
            Call("DecidableRel", Call("Adj", g)), CloseBracket, Comma, Sp,
            Equal(Call("laziness", g), sum))));
    }

    private static Formula DoubleStarFormula()
    {
        Formula n = F.Id("n");
        return All("n", Nat(), Implies(Le(new Formula.Number(4), n),
            Equal(Call("doubleStar", n), Call("DS",
                new Formula.Binary(n, FormulaBinaryOperator.Subtract, new Formula.Number(3)),
                new Formula.Number(1)))));
    }

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("n"), g = F.Id("G");
        Formula graph = Graph(n);
        Formula domain = Implies(
            Le(new Formula.Number(4), n),
            All("G", graph,
                Seq(OpenBracket, Call("DecidableRel", Call("Adj", g)), CloseBracket, Comma, Sp,
                Implies(Call("Connected", g),
                    Implies(Call("Connected", Call("compl", g)),
                        Le(Call("laziness", g),
                            Call("laziness", Call("doubleStar", n))))))));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Parenthesized(All("n", Nat(), domain)));
    }

    private static DocumentBlock Def(string name, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(name), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Subtract(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Product(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Power(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula FiniteSum(string name, Formula n, Formula body) =>
        Seq(Sum, Underscore, Grp(Seq(F.Id(name), InMacro, Fin(n))), Sp, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));

    private static Formula PolynomialFormula()
    {
        Formula c = F.Id("c"), x = F.Id("x"), k = F.Id("k");
        return Equal(Call("polynomial", c, x), FiniteSum("k", F.Id("d"), Product(Call("c", k), Power(x, k))));
    }

    private static Formula PairPolynomialFormula()
    {
        Formula K = F.Id("K"), x = F.Id("x"), y = F.Id("y"), r = F.Id("r"), s = F.Id("s"), d = F.Id("d");
        return Equal(Call("pairPolynomial", K, x, y), FiniteSum("r", d, FiniteSum("s", d,
            Product(Product(Call("K", r, s), Power(x, r)), Power(y, s)))));
    }

    private static Formula MomentFormula()
    {
        Formula A = F.Id("A"), K = F.Id("K"), v = F.Id("v"), r = F.Id("r"), s = F.Id("s"), d = F.Id("d");
        Formula Entry(Formula exponent) => Seq(Parenthesized(Power(A, exponent)), Underscore, Grp(Seq(v, Comma, v)));
        return Equal(Call("momentSum", A, K), FiniteSum("v", F.Id("n"), FiniteSum("r", d, FiniteSum("s", d,
            Product(Product(Call("K", r, s), Entry(r)), Entry(s))))));
    }

    private static Formula PowerTableFormula()
    {
        Formula L = F.Id("L"), d = F.Id("d"), k = F.Id("k"), one = new Formula.Number(1);
        Formula step = All("k", Fin(d), Equal(Call("T", Add(k, one)), Product(Call("T", k), L)));
        Formula bound = new Formula.Relation(k, FormulaRelationOperator.LessThan, Add(d, one));
        return Implies(And(Equal(Call("T", new Formula.Number(0)), one), step),
            All("k", Nat(), Implies(bound, Equal(Power(L, k), Call("T", k)))));
    }

    private static Formula CertificateFormula()
    {
        Formula L = F.Id("L"), K = F.Id("K"), q = F.Id("q"), B = F.Id("B"), W = F.Id("W");
        Formula x = F.Id("x"), y = F.Id("y"), scale = F.Id("s"), moment = F.Id("m");
        Formula P(Formula c, Formula a) => Call("polynomial", c, a);
        Formula Q(Formula a, Formula b) => Call("pairPolynomial", K, a, b);
        Formula annihilator = Equal(P(q, L), new Formula.Number(0));
        Formula off = All("x", Real(), All("y", Real(), Equal(Product(Parenthesized(Subtract(x, y)), Q(x, y)),
            Subtract(Product(P(q, x), P(B, y)), Product(P(q, y), P(B, x))))));
        Formula diag = All("x", Real(), Equal(Q(x, x), Add(scale, Product(P(q, x), P(W, x)))));
        Formula contraction = Equal(Call("momentSum", L, K), moment);
        return Implies(And(annihilator, And(off, And(diag, contraction))),
            Equal(Product(scale, Call("laziness", F.Id("G"))), moment));
    }

    private static DocumentBlock CertificateDeclaration(string name, string title, Formula formula, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
