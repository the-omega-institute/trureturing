using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class MaximalIdealReductionRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef DomainClassification =
        LibraryNoteRef.Create("D5/L/QuadraticForms/cabrera2022domains");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximal-ideal reductions do not determine perfect rank-two evolution algebras.",
        H("Maximal-ideal reductions of perfect free rank-two evolution algebras"),
        Blocks(
            Node("PerfectEvolution", EvolutionFormula(),
                "The carrier is the free rank-two module of functions from Fin 2 to S. "
                + "The structure records its bilinear multiplication and a natural basis with zero mixed products between distinct basis vectors. These imply commutativity. "
                + "Perfection says that the S-linear span of all products equals the whole module.",
                AssessedProvenance.FromRepo(Survey), DescribeRole.Definition),
            Node("MultiplicativelyEquivalent", EquivalenceFormula(),
                "An isomorphism is a linear equivalence preserving every product. "
                + "The predicate works over any commutative coefficient ring and common module carrier, so it also applies over the quotient ring.",
                AssessedProvenance.FromRepo(Survey), DescribeRole.Definition),
            Node("QuotientModule", QuotientContext(Eqn(Q, Quotient(Free, Paren(Seq(I, Sp, Cdot, Sp, Name("top")))))),
                "The carrier is the actual module quotient by the submodule I times the full free module. "
                + "The scalar action of S/I on a representative is induced by multiplication by a representative in S.",
                AssessedProvenance.FromRepo(Survey), DescribeRole.Definition),
            Node("quotientProduct", QuotientProductSignature(),
                "The ideal product submodule consists exactly of the vectors with both coordinates in I. "
                + "Coordinate reduction therefore identifies the actual quotient with the free rank-two module over S/I. "
                + "The reduced multiplication table extends bilinearly there and transports back to the actual quotient. "
                + "Here the map mk indexed by I is the canonical projection from Fin 2 → S to QuotientModule I.",
                AssessedProvenance.FromRepo(Survey), DescribeRole.Definition,
                explanation: [new DocumentBlock.DisplayFormula(Disp(QuotientProductRepresentativeLaw()))]),
            Node("claim", Logic(Name("claim"), FormulaLogicOperator.Iff, ClaimBody()),
                "Question 4 asks “Do the reductions E/𝔪E at maximal ideals determine E?” "
                + "The assertion here quantifies over commutative rings and pairs of perfect free rank-two evolution algebras over the same ring. "
                + "It assumes a multiplicative linear equivalence of their actual quotient algebras over S/I at each maximal ideal I and concludes a multiplicative S-linear equivalence.",
                AssessedProvenance.FromLiterature(Survey), DescribeRole.Definition),
            Node("result", Seq(Neg, Sp, Paren(ClaimBody())),
                "The domain classification in §4.2 and Theorem 1(2) gives unit cube conditions for the two-cycle family. "
                + "This criterion already gives a negative instance over the localization of the integers at 3. "
                + "The parameters 1 and 4 agree in its residue field, and the 2-adic valuations of 4 and 16 rule out rational cubes. "
                + "The formal result uses a finite local nonreduced ring, the dual numbers over the field with three elements, with ε nonzero and ε² = 0. "
                + "On the natural basis e, f set e² = f, f² = te and ef = 0, with t = 1 + ε and t = 1 respectively. "
                + "Both parameters are units, so the squares span the module. Every maximal ideal contains ε, so the quotient products agree under the identity on the quotient module. "
                + "For t = 1 the vector (1,1) is a nonzero idempotent. For t = 1 + ε an idempotent (x,y) satisfies y = x² and x = (1 + ε)x⁴. "
                + "If the constant coefficient of x vanishes then x² = 0, so x and y vanish. Otherwise x is a unit and cancellation forces 1 = (1 + ε)x³. "
                + "Every cube has zero ε-coefficient in characteristic three. The ε-coefficient on the right is the cube of the nonzero constant coefficient of x, which is a contradiction. "
                + "Every multiplicative linear equivalence preserves nonzero idempotents.",
                AssessedProvenance.FromRepo(Survey, DomainClassification), DescribeRole.Theorem,
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kmv-q4-finite-free-perfect-rank-two-reconstruction"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role, OpenProblemResolutionClaim? resolution = null,
        params DocumentBlock[] explanation) => Describe.Lean(
            DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name), H(name),
            StatementSource.FromAuthor(Disp(formula)), provenance,
            Blocks([Paragraph(DefinitionDsl.Text(prose)), .. explanation]), role,
            openProblemResolutionClaim: resolution);

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Name(name), args);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Typed(Formula value, Formula type) => Seq(value, Sp, Colon, Sp, type);
    private static Formula Bind(Formula quantifier, Formula x, Formula type, Formula body) =>
        Seq(quantifier, Sp, Paren(Typed(x, type)), Comma, Sp, Paren(body));
    private static Formula All(Formula x, Formula type, Formula body) => Bind(Forall, x, type, body);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Paren(a), op, Paren(b));
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Quotient(Formula carrier, Formula ideal) => Paren(Seq(carrier, Slash, ideal));
    private static Formula Product(Formula ring, Formula carrier) =>
        Call("LinearMap", ring, carrier, Call("LinearMap", ring, carrier, carrier));
    private static Formula OverRing(Formula body) => All(S, Name("Type"), Instance(Call("CommRing", S), body));
    private static Formula QuotientContext(Formula body) => OverRing(All(I, Call("Ideal", S), body));
    private static Formula S => X("S");
    private static Formula I => X("I");
    private static Formula Q => Call("QuotientModule", I);
    private static Formula Free => Paren(Seq(Call("Fin", D(2)), Sp, To, Sp, S));
    private static Formula Pair(Formula a, Formula b) => Paren(Seq(a, Comma, Sp, b));
    private static Formula Projection(Formula value, string member) => Seq(value, Dot, Name(member));
    private static Formula Reduced(Formula product) => Call("quotientProduct", I, product);

    private static Formula EvolutionFormula()
    {
        var b = X("b");
        var x = X("x");
        var y = X("y");
        var i = X("i");
        var j = X("j");
        var finTwo = Call("Fin", D(2));
        var natural = All(i, finTwo, All(j, finTwo,
            Imp(new Formula.Relation(i, FormulaRelationOperator.NotEqual, j),
                Eqn(App(Mu, App(b, i), App(b, j)), D(0)))));
        var products = Seq(OpenBrace, App(Mu, x, y), Sp, Mid, Sp,
            Typed(Pair(x, y), Seq(Free, Sp, Times, Sp, Free)), CloseBrace);
        var perfect = Eqn(Call("span", S, products), Name("top"));
        return OverRing(Eqn(Call("PerfectEvolution", S), Seq(OpenBrace,
            Typed(Mu, Product(S, Free)), Comma, Sp,
            Typed(b, Call("Basis", finTwo, S, Free)), Comma, Sp,
            natural, Comma, Sp, perfect, CloseBrace)));
    }

    private static Formula EquivalenceFormula()
    {
        var m = X("M");
        var f = X("F");
        var x = X("x");
        var y = X("y");
        var compatible = All(x, m, All(y, m, Eqn(App(f, App(Mu, x, y)), App(Nu, App(f, x), App(f, y)))));
        var equiv = Bind(Exists, f, Call("LinearEquiv", S, m, m), compatible);
        var law = Logic(Call("MultiplicativelyEquivalent", S, Mu, Nu), FormulaLogicOperator.Iff, equiv);
        return OverRing(All(m, Name("Type"), Instance(Call("AddCommGroup", m), Instance(Call("Module", S, m),
            All(Mu, Product(S, m), All(Nu, Product(S, m), law))))));
    }

    private static Formula QuotientProductSignature() =>
        Typed(Seq(Name("quotientProduct"), Sp, OpenBrace, Typed(S, Name("Type")), CloseBrace, Sp,
            OpenBracket, Call("CommRing", S), CloseBracket, Sp,
            Paren(Typed(I, Call("Ideal", S))), Sp, Paren(Typed(Mu, Product(S, Free)))),
            Product(Quotient(S, I), Q));

    private static Formula QuotientProductRepresentativeLaw()
    {
        var x = X("x");
        var y = X("y");
        var mk = new Formula.Subscript(Name("mk"), I);
        var law = Eqn(App(Reduced(Mu), App(mk, x), App(mk, y)), App(mk, App(Mu, x, y)));
        return QuotientContext(All(Mu, Product(S, Free), All(x, Free, All(y, Free, law))));
    }

    private static Formula ClaimBody()
    {
        var a = X("A");
        var b = X("B");
        var mu = Projection(a, "mul");
        var nu = Projection(b, "mul");
        var reducedEquivalence = Call("MultiplicativelyEquivalent", Quotient(S, I), Reduced(mu), Reduced(nu));
        var hypothesis = All(I, Call("Ideal", S), Imp(Projection(I, "IsMaximal"), reducedEquivalence));
        var conclusion = Call("MultiplicativelyEquivalent", S, mu, nu);
        return OverRing(All(a, Call("PerfectEvolution", S), All(b, Call("PerfectEvolution", S),
            Imp(hypothesis, conclusion))));
    }
}
