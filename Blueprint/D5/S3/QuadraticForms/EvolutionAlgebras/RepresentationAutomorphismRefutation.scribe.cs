using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class RepresentationAutomorphismRefutationDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/QuadraticForms/EvolutionAlgebras/";
    private const string Prefix = Directory + "RepresentationAutomorphismRefutation.";
    private const string Shared = Directory + "TightPAlgebraHopfRefutation.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef Representations =
        LibraryNoteRef.Create("D5/L/QuadraticForms/cabreracasado2024hopf");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A perfect evolution algebra with nontrivial automorphisms admits no faithful representation.",
        H("Automorphisms and faithful representations in Question 38"),
        Blocks(
            Paragraph(Text("The representation law of §4 uses four coefficients and the shared product "),
                Ref(Shared + "pProduct"),
                Text(". The map s.hom is the multiplicative linear involution.")),
            new DocumentBlock.DisplayFormula(RepresentationProduct()),
            DescribeNode("TrivialAut", TrivialAutFormula(),
                "Every multiplicative K-linear equivalence of V with itself is the identity.",
                AssessedProvenance.FromRepo(), DescribeRole.Definition),
            DescribeNode("NoFaithfulRepresentation", NoFaithfulRepresentationFormula(),
                "The source field is in Type 0. The source carrier and target have independent universes v and w, in that order. At each target universe the predicate excludes all associative commutative K-algebras there, including nonunital, nonreduced and infinite-dimensional ones. The representation law holds for every ordered pair of source elements.",
                AssessedProvenance.FromRepo(Representations), DescribeRole.Definition),
            DescribeNode("claim", Equal(Name("claim"), ClaimBody()),
                "Question 38 asks “Is Aut(A)=1 equivalent to the non-existence of faithful associative commutative representations?” The source field, source space and representation targets are in Type 0. The conditions on μ require a natural basis and that the span of all products be the whole space.",
                AssessedProvenance.FromLiterature(Survey), DescribeRole.Definition,
                Seq(Name("claim"), Sp, Colon, Sp, Name("Prop"))),
            DescribeNode("result", Seq(Neg, Sp, Name("claim")),
                "Over 𝔽₂ take a natural basis e₀, e₁, f with e₀² = e₀, e₁² = e₁ and f² = e₀ + e₁ + f. The squares span the space. Swapping e₀ and e₁ and fixing f is a nonidentity multiplicative linear automorphism. The subalgebra on x = e₀ + e₁ and y = f has x² = x, y² = x + y and xy = yx = 0. This is the A₃,₁ obstruction of Cabrera Casado et al., Theorem 3.10. In every target universe the image equations for each coefficient quadruple force the image of x to vanish, which contradicts injectivity. The result uses this obstruction at target universe zero.",
                AssessedProvenance.FromRepo(Survey, Representations), DescribeRole.Theorem,
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kmv-q38-representation-automorphism"), ResolutionKind.Refuted)))));

    private static DocumentBlock DescribeNode(string name, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role, Formula? type = null,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(name), StatementSource.FromAuthor(Disp(formula)), provenance,
            type is null
                ? Blocks(Paragraph(Text(prose)))
                : Blocks(new DocumentBlock.DisplayFormula(type), Paragraph(Text(prose))),
            role, openProblemResolutionClaim: resolution);

    private static Formula K => F.Id("K");
    private static Formula V => F.Id("V");
    private static Formula B => F.Id("B");
    private static Formula P => F.Id("p");
    private static Formula G => F.Id("g");
    private static Formula A => F.Id("a");
    private static Formula C => F.Id("b");
    private static Formula Rho => F.Rho;
    private static Formula S => F.Id("s");
    private static Formula FieldLevel => F.Id("u");
    private static Formula SourceLevel => F.Id("v");
    private static Formula TargetLevel => F.Id("w");
    private static Formula TypeAt(Formula level) => Seq(Name("Type"), Sp, level);
    private static Formula SmallType => TypeAt(D(0));
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Named(string name, params Formula[] args) => App(Name(name), args);
    private static Formula Predicate(string name, Formula firstLevel, Formula secondLevel) =>
        App(new Formula.Power(Name(name), Seq(firstLevel, Comma, Sp, secondLevel)), Mu);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Paren(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, Paren(body));
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, Paren(b));
    private static Formula LMap(Formula source, Formula target) => Named("LinearMap", K, source, target);
    private static Formula Product => LMap(V, LMap(V, V));

    private static Formula SourceContext(Formula fieldType, Formula spaceType, Formula body) =>
        All(K, fieldType, All(V, spaceType, Instance(Named("Field", K),
            Instance(Named("AddCommGroup", V), Instance(Named("Module", K, V), body)))));

    private static Formula TrivialAutFormula()
    {
        var multiplicative = All(A, V, All(C, V,
            Equal(App(G, App(Mu, A, C)), App(Mu, App(G, A), App(G, C)))));
        var trivial = All(G, Named("LinearEquiv", K, V, V),
            Imp(multiplicative, Equal(G, App(Seq(Name("LinearEquiv"), Dot, Name("refl")), K, V))));
        return SourceContext(TypeAt(FieldLevel), TypeAt(SourceLevel), All(Mu, Product,
            Equal(Predicate("TrivialAut", FieldLevel, SourceLevel), trivial)));
    }

    private static Formula NoFaithfulRepresentationFormula()
    {
        var law = All(A, V, All(C, V,
            Equal(App(Rho, App(Mu, A, C)), Named("pProduct", P, S, App(Rho, A), App(Rho, C)))));
        var injective = App(Seq(Name("Function"), Dot, Name("Injective")), Rho);
        var coefficients = Seq(Named("Fin", D(4)), Sp, To, Sp, K);
        var excluded = All(P, coefficients, All(S, Named("Involution", K, B),
            All(Rho, LMap(V, B), Imp(injective, Imp(law, Name("False"))))));
        var targets = All(B, TypeAt(TargetLevel), Instance(Named("NonUnitalCommRing", B),
            Instance(Named("Module", K, B), Instance(Named("IsScalarTower", K, B, B),
                Instance(Named("SMulCommClass", K, B, B), excluded)))));
        return SourceContext(SmallType, TypeAt(SourceLevel), All(Mu, Product,
            Equal(Predicate("NoFaithfulRepresentation", SourceLevel, TargetLevel), targets)));
    }

    private static Formula ClaimBody()
    {
        var equivalence = new Formula.Logic(Predicate("TrivialAut", D(0), D(0)), FormulaLogicOperator.Iff,
            Predicate("NoFaithfulRepresentation", D(0), D(0)));
        return SourceContext(SmallType, SmallType, Instance(Named("FiniteDimensional", K, V),
            All(Mu, Product,
                Imp(Named("IsEvolutionAlgebra", Mu),
                    Imp(Equal(Named("square", Mu), Name("top")), equivalence)))));
    }

    private static Formula RepresentationProduct()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var hom = Seq(S, Dot, Name("hom"));
        var sx = App(hom, x);
        var sy = App(hom, y);
        var coefficients = Seq(Named("Fin", D(4)), Sp, To, Sp, K);
        var law = Equal(Named("pProduct", P, S, x, y),
            Add(Add(Add(Term(0, x, y), Term(1, x, sy)), Term(2, sx, y)), Term(3, sx, sy)));
        return All(K, SmallType, Instance(Named("Field", K), All(B, TypeAt(TargetLevel),
            Instance(Named("NonUnitalCommRing", B), Instance(Named("Module", K, B),
                All(P, coefficients, All(S, Named("Involution", K, B), All(x, B, All(y, B, law)))))))));
    }

    private static Formula Term(byte i, Formula x, Formula y) =>
        Seq(App(P, D(i)), Sp, Cdot, Sp, Paren(Seq(x, Sp, Times, Sp, y)));
}
