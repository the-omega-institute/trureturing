using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ResidueRings;

internal sealed class DivisibilityEscapeDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula All(string x, Formula t, Formula body) =>
        Seq(Forall, Sp, P(Seq(V(x), Colon, Sp, t)), Comma, Sp, body);
    private static Formula Positive(Formula n, Formula body) =>
        Seq(Forall, Sp, OpenBracket, Call("NeZero", n), CloseBracket, Comma, Sp, body);
    private static Formula Eqn(Formula x, Formula y) => Seq(x, F.Eq, y);
    private static Formula If(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Both(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Equiv(Formula a, Formula b) => Seq(P(a), Sp, Iff, Sp, P(b));
    private static Formula Mul(Formula x, Formula y) => Seq(x, Cdot, Sp, y);
    private static Formula Pred(Formula x) => P(Seq(x, Minus, D(1)));
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Z(Formula n) => Call("ZMod", n);
    private static Formula S => V("S");
    private static Formula A => V("p");
    private static Formula Q => V("q");
    private static Formula X => V("x");
    private static Formula Y => V("y");
    private static Formula In(Formula x, Formula s) => Seq(x, Sp, InMacro, Sp, s);
    private static Formula Product(Formula s, Formula body) =>
        Seq(new Formula.Subscript(Prod, In(A, s)), Sp, body);
    private static Formula N => Product(S, A);
    private static Formula M => Mul(A, Q);
    private static Formula Factor => P(Seq(new Formula.Power(Pred(A), D(2)), Plus, D(1)));
    private static Formula Windows(Formula body) =>
        All("S", Call("Finset", Nat), Positive(N, body));
    private static Formula Moduli(Formula body) =>
        All("p", Nat, All("q", Nat, Positive(A, Positive(Q, body))));
    private static Formula W => Call("window", S);
    private static Formula C => Call("mixed", A, Q);
    private static Formula Full(Formula c) => Call("fullIndexSet", c);
    private static Formula Escape(Formula c) => Call("escapeNumerator", c, Full(c));
    private static Formula AtMostTwo => new Formula.Relation(A,
        FormulaRelationOperator.LessThanOrEqual, D(2));
    private static Formula Div(Formula x) =>
        new Formula.Relation(A, FormulaRelationOperator.Divides, Call("val", x));
    private static Formula Kernel(Formula c, Formula i, Formula n, Formula eq) =>
        All("x", Z(n), All("y", Z(n), Equiv(Call("agrees",
            Call("primitives", Call("theoremAt", c, i)), X, Y), eq)));
    private static Formula Window() => Windows(Seq(Forall, Sp, In(A, S), Comma, Sp,
        Kernel(W, A, N, Equiv(Div(X), Div(Y)))));
    private static Formula SupportLaw()
    {
        var support = Seq(OpenBrace, In(A, S), Sp, Mid, Sp, Neg, Sp, P(Div(X)), CloseBrace);
        var fiber = Seq(OpenBrace, X, Colon, Sp, Z(N), Sp, Mid, Sp,
            Eqn(support, V("D")), CloseBrace);
        var sizes = All("D", Call("Finset", Nat), If(Seq(V("D"), Sp, Subseteq, Sp, S),
            Eqn(Call("card", fiber), Product(V("D"), Pred(A)))));
        var zero = Equiv(Eqn(Escape(W), D(0)), Seq(Forall, Sp, In(A, S), Comma, Sp, AtMostTwo));
        return Windows(If(Call("Pairwise", S, V("Coprime")),
            Both(Eqn(Escape(W), Seq(Product(S, Factor), Minus, N)), Both(zero, sizes))));
    }
    private static Formula Mixed()
    {
        Formula Residue(Formula x) => Call("residue", Q, Call("val", x));
        return Moduli(Both(Kernel(C, V("false"), M, Eqn(Residue(X), Residue(Y))),
            Kernel(C, V("true"), M, Equiv(Div(X), Div(Y)))));
    }
    private static Formula Completion()
    {
        Formula Lift(string name) => Call("CRTinv", A, Q, V(name), V("r"));
        Formula Nonzero(string name) => Seq(V(name), Sp, Neq, Sp, D(0));
        var pairs = Seq(OpenBrace, In(V("z"), Call("escapePairs", C, Full(C))), Sp, Mid, Sp,
            Call("agrees", V("B"), Call("fst", V("z")), Call("snd", V("z"))), CloseBrace);
        var injective = All("r", Z(Q), All("a", Z(A), All("b", Z(A),
            If(Nonzero("a"), If(Nonzero("b"), If(Call("agrees", V("B"), Lift("a"), Lift("b")),
                Eqn(V("a"), V("b"))))))));
        return All("B", Call("PrimitiveBundle", Z(M)),
            Equiv(Eqn(Call("card", pairs), D(0)), injective));
    }
    private static Formula Refinement()
    {
        var before = Eqn(Call("escapeNumerator", C, Call("without", C, V("true"))),
            Mul(Mul(Q, A), Pred(A)));
        var after = Mul(Mul(Q, Pred(A)), P(Seq(A, Minus, D(2))));
        var rate = Eqn(Call("escapeRate", C, Full(C)),
            new Formula.Fraction(after, Mul(M, Pred(M))));
        var closed = Equiv(Eqn(Escape(C), D(0)), AtMostTwo);
        Formula Gain(string b) => Call("uniqueCaptureCount", C, V(b));
        var cut = Eqn(Gain("true"), Mul(Mul(D(2), Q), Pred(A)));
        var residue = Eqn(Gain("false"), Mul(Mul(Q, Pred(Q)), Factor));
        var essential = Equiv(Call("CatalogIrredundant", C),
            Both(Seq(D(1), Lt, A), Seq(D(1), Lt, Q)));
        return Moduli(If(Call("Coprime", A, Q), Both(before, Both(Eqn(Escape(C), after),
            Both(rate, Both(closed, Both(cut, Both(residue, Both(essential, Completion())))))))));
    }
    private static DocumentBlock Item(string name, string title, Formula statement,
        string prose, DescribeRole role = DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create("divisibility-escape-" + name.Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Arith/ResidueRings/DivisibilityEscape." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Divisibility detects the zero coordinate in each Chinese remainder factor. "
        + "Counting the other choices gives exact ordered collision counts.",
        H("How much of a residue does divisibility reveal?"), Blocks(
            Paragraph(Text("Two distinct residues escape together if every selected observation "
                + "agrees on them. Counting both orders lets us square each fiber size and then "
                + "remove one diagonal pair per residue.")),
            Item("arena", "One period",
                All("n", Nat, Positive(V("n"),
                    Eqn(Call("arena", V("n")), Call("ofFintype", Z(V("n")))))),
                "The arena contains every residue class once. Its canonical representative "
                + "lies between zero and the modulus minus one."),
            Item("window", "One cut per factor", Window(),
                "The indices are exactly the members of S. Each observation tests divisibility "
                + "of the representative by its index. This is equivalent to vanishing of its "
                + "image modulo that factor."),
            Item("window_escape", "The nonzero support and its fibers", SupportLaw(),
                "The factors in S are pairwise coprime. By the Chinese remainder theorem "
                + "a support D fixes zero outside D and permits all nonzero residues inside D. "
                + "Summing the squared sizes over all subsets expands the product. Each factor "
                + "contributes at least its own size, with strict increase exactly above two. "
                + "Thus a squarefree prime window closes precisely when every prime is two. "
                + "The empty product gives one state and no escaping pair.",
                DescribeRole.Theorem),
            Item("mixed", "A residue and a divisibility test", Mixed(),
                "The two indices are false and true. The first gives the full residue modulo q "
                + "and the second tests divisibility by p. Their kernels make sense even "
                + "before assuming coprimality."),
            Item("residue_refinement", "Exact gains and the last unresolved pairs", Refinement(),
                "For coprime moduli, CRTinv takes a residue modulo p and a residue modulo q "
                + "to the unique joint class. For each fixed second coordinate the cut splits "
                + "p choices into one zero and p minus one nonzero choices. The two orders of "
                + "a cross pair explain the factor of two. Omitting the residue allows "
                + "different second coordinates within either part. The rate uses rational "
                + "division, with zero at the one-state boundary. Subtractions of natural "
                + "numbers stop at zero. For prime p the cut closes the window exactly at two. "
                + "The additional bundle may have a finite index type in any universe. "
                + "In the remaining fibers it must separate precisely the distinct nonzero "
                + "choices, which for prime p are the units.",
                DescribeRole.Theorem))));
}
