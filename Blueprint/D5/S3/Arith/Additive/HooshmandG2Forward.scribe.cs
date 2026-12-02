using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandG2ForwardDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Arith/Additive/HooshmandG2Forward.result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula C = F.Id("C");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Subsets = Call("Set", G);
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Cardinal = Seq(Name("Cardinal"), Sp, F.Id("u"));
    private static readonly Formula AlephZero = new Formula.Subscript(Name("aleph"), D(0));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exhaustive nonstabilizing left differences force countably infinite maximal right subfactors.",
        H("The forward implication of Hooshmand's §1.4(g2)"),
        Blocks(Describe.Lean(
            DescribeId.Create("hooshmand-g2-forward-result"), DeclarationHandle.Create(Result),
            H("Attained singleton spectrum and both right subindices"),
            StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The result uses the definitions from HooshmandG1Refutation. The recurrence is "),
                    Math(IterationFormula()), Text(" as in §1.1. The cover in the parent question (g) ranges over strictly positive indices. The requirement that consecutive terms differ starts at index zero. "
                    + "By well-ordering of the natural numbers, this requirement says that there is no least consecutive-equality index. "
                    + "The cardinality of B is the cardinality of its subtype. Equality with the singleton includes attainment. "
                    + "The supremum and infimum are the two right subindices of §1.2. Their common value gives the right index in the forward direction of §1.4(g2).")),
                Paragraph(Text(
                    "Every positive iterate contains the identity and is invariant under inversion. The identity makes the positive iterates increasing. "
                    + "Hooshmand's collision test in Eq. (1) gives D₁B = G for a maximal direct right subset B. A point outside the product could be inserted without a collision, using inversion invariance for the reversed order. "
                    + "More generally, if finitely many right translates D₁b cover G, exhaustiveness puts all the translating elements into one common positive level Dₘ, which also contains D₁. "
                    + "The ordered product D₁B lies in DₘDₘ = Dₘ₊₁. Then Dₘ₊₁ is the whole group and equals Dₘ₊₂, contradicting the hypothesis.")),
                Paragraph(Text(
                    "Proposition 2.18(c) and Corollary 2.21 give the countable consequence when D₁ has no finite right-translate cover. "
                    + "The Lean proof obtains exactly the needed cover contradiction for finite maximal right subsets. "
                    + "It applies Zorn's lemma to direct right subsets, since any two points of a chain union lie in a common member and satisfy the collision test there. "
                    + "Every maximal right subset is therefore infinite and countable, and at least one exists."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("hooshmand-2026-g2-forward"), ResolutionKind.Proved))),
        []));

    private static Formula Name(string value) => Seq(Operatorname, Grp(F.Id(value)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Name(name), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Binder(Formula x, Formula type) => Par(Seq(x, Colon, Sp, type));
    private static Formula Instance(string name) => Seq(OpenBracket, Call(name, G), CloseBracket);
    private static Formula Quantify(Formula quantifier, Formula x, Formula type, Formula body) =>
        Seq(quantifier, Sp, Binder(x, type), Comma, Sp, body);
    private static Formula All(Formula x, Formula type, Formula body) => Quantify(Forall, x, type, body);
    private static Formula Some(Formula x, Formula type, Formula body) => Quantify(Exists, x, type, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Subset(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.SubsetOf, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Implies, Par(right));
    private static Formula SetOf(Formula x, Formula type, Formula body) =>
        Seq(OpenBrace, x, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);
    private static Formula Iter(Formula n) => Call("iter", A, n);

    private static Formula Direct(Formula right)
    {
        var pair = F.Id("p");
        var first = Seq(pair, Dot, D(1));
        var second = Seq(pair, Dot, D(2));
        var product = new Formula.Binary(Call("val", first), FormulaBinaryOperator.Multiply, Call("val", second));
        var domain = Seq(Call("Subtype", A), Sp, Times, Sp, Call("Subtype", right));
        return Call("Injective", Par(Seq(LambdaLower, Sp, pair, Colon, Sp, domain, Comma, Sp, product)));
    }

    private static Formula IterationFormula()
    {
        var next = new Formula.Binary(N, FormulaBinaryOperator.Add, D(1));
        var inverse = new Formula.Power(Par(Iter(N)), Seq(Minus, D(1)));
        var difference = new Formula.Binary(inverse, FormulaBinaryOperator.Multiply, Iter(N));
        return And(Eq(Iter(D(0)), A), All(N, Naturals, Eq(Iter(next), difference)));
    }

    private static Formula ResultFormula()
    {
        var bCard = Call("mk", Call("Subtype", B));
        var c = F.Id("c");
        var x = F.Id("x");
        var maximal = All(C, Subsets, Implies(Subset(B, C), Implies(Direct(C), Subset(C, B))));
        var spectrum = SetOf(c, Cardinal, Some(B, Subsets, And(And(Direct(B), maximal), Eq(bCard, c))));
        var positive = SetOf(x, G, Some(N, Naturals, And(
            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, N),
            new Formula.Relation(x, FormulaRelationOperator.MemberOf, Iter(N)))));
        var next = new Formula.Binary(N, FormulaBinaryOperator.Add, D(1));
        var noEquality = All(N, Naturals, new Formula.Relation(Iter(N), FormulaRelationOperator.NotEqual, Iter(next)));
        var conclusion = And(Eq(spectrum, Seq(OpenBrace, AlephZero, CloseBrace)),
            And(Eq(Call("sSup", Call("cardinalSpectrum", A)), AlephZero),
                Eq(Call("sInf", Call("cardinalSpectrum", A)), AlephZero)));
        return Seq(Forall, Sp, Binder(G, Seq(Name("Type"), Sp, F.Id("u"))), Sp,
            Instance("Group"), Sp, Instance("Countable"), Sp, Instance("Infinite"), Comma, Sp,
            All(A, Subsets, Implies(Call("Nonempty", A),
                Implies(Eq(positive, Call("univ", G)), Implies(noEquality, conclusion)))));
    }
}
