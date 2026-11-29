using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class UncountableRankOneEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.";
    private static readonly LibraryNoteRef Cfv =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pointwise finite rank does not suffice for a Hamel evolution envelope in uncountable dimension.",
        H("An uncountable rank-one-square obstruction to evolution embeddings"),
        Blocks(
            Describe.Lean(DescribeId.Create("source-space"), DeclarationHandle.Create(Prefix + "A"),
                H("Binary sequence space"),
                StatementSource.FromAuthor(Disp(Eq(A, Parens(Product(Parens(Sequences), FiniteSequences, K))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The product of vector spaces is nested with the first two factors "
                    + "paired together. The first factor contains all binary sequences. Finsupp denotes finitely "
                    + "supported functions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("source-multiplication"),
                DeclarationHandle.Create(Prefix + "multiplication"),
                H("Multiplication into the central line"),
                StatementSource.FromAuthor(Disp(Multiplication())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The central line is the last scalar factor. Pair(a,y) sums a(n)y(n) "
                        + "over the finite support of a. The multiplication adds this pairing to its "
                        + "transpose. This is the one-dimensional-square construction of Dolores Martín "
                        + "Barquero, Cándido Martín González and Juana Sánchez-Ortega, Theorem 3.2 of "
                        + "Commutative Algebras with One-Dimensional Square (doi:10.1007/s00009-025-02812-7)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("registered-obstruction"),
                DeclarationHandle.Create(Prefix + "registered_obstruction"),
                H("No Hamel natural-basis envelope"),
                StatementSource.FromAuthor(Disp(Obstruction())),
                AssessedProvenance.FromRepo(Cfv),
                Blocks(
                    Paragraph(Text("Rank means Hamel dimension over the binary field. Sq is the span of "
                        + "all products and Cube is the span of all left-associated triple products. "
                        + "Every product lies on the central line, which annihilates the algebra. This "
                        + "gives associativity, the zero cube and the pointwise rank bound. Pairing a "
                        + "coordinate tester with the all-ones sequence gives a generator of the line. "
                        + "The source has uncountable Hamel rank, since a countable Hamel basis over "
                        + "the binary field would give a countable finitely supported coordinate space.")),
                    Paragraph(Text("Suppose f is an injective multiplicative linear map. Take the countable "
                        + "union of the finite supports of the images of the testers (0, δₙ, 0). "
                        + "For a source sequence x, restrict the Hamel coordinates of f(x, 0, 0) to that "
                        + "union. Equal restrictions give equal products with each tester image, since "
                        + "mixed basis products vanish. Multiplicativity and injectivity then recover every "
                        + "bit of x. This injects all binary sequences into a countable space of finitely "
                        + "supported binary functions, contrary to Cantor's diagonal argument.")),
                    Paragraph(Text("Bilin(K,E) and Lin(K,A,E) are spaces of bilinear products and linear "
                        + "maps. The target carrier and Hamel basis index have independent universes v "
                        + "and w, with no bound on the basis cardinality. The countable Hamel basis "
                        + "criterion gives a positive answer to Costoya, Fernández Ouaridi and Viruel's "
                        + "Question 2.3 in countable dimension. This example shows that the finite-rank "
                        + "converse fails in unrestricted dimension even over the binary field."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula Pair(Formula a, Formula b) => Parens(Seq(a, Comma, Sp, b));
    private static Formula Product(Formula a, Formula b, Formula c) => Seq(Parens(Seq(a, Sp, Times, Sp, b)), Sp, Times, Sp, c);
    private static Formula TypeAt(string level) => new Formula.Subscript(Name("Type"), X(level));
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Rel(Formula a, FormulaRelationOperator relation, Formula b) =>
        new Formula.Relation(a, relation, b);
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parens(a), FormulaLogicOperator.Implies, b);
    private static Formula K => new Formula.Subscript(Seq(Mathbb, Grp(X("F"))), D(2));
    private static Formula N => Seq(Mathbb, Grp(X("N")));
    private static Formula A => X("A");
    private static Formula Mu => X("mu");
    private static Formula Sequences => new Formula.TypeArrow(N, K);
    private static Formula FiniteSequences => Call("Finsupp", N, K);
    private static Formula Rank(Formula space) => Call("Rank", K, space);

    private static Formula Multiplication()
    {
        var scalar = new Formula.Binary(Call("Pair", X("a"), X("y")), FormulaBinaryOperator.Add,
            Call("Pair", X("b"), X("x")));
        var product = Eq(Apply(Mu, Pair(Pair(X("x"), X("a")), X("s")), Pair(Pair(X("y"), X("b")), X("t"))),
            Pair(Pair(D(0), D(0)), scalar));
        return All("x", Parens(Sequences), All("a", FiniteSequences, All("s", K,
            All("y", Parens(Sequences), All("b", FiniteSequences, All("t", K, product))))));
    }

    private static Formula Obstruction()
    {
        var x = X("x");
        var y = X("y");
        var z = X("z");
        var comm = All("x", A, All("y", A, Eq(Apply(Mu, x, y), Apply(Mu, y, x))));
        var assoc = All("x", A, All("y", A, All("z", A,
            Eq(Apply(Mu, Apply(Mu, x, y), z), Apply(Mu, x, Apply(Mu, y, z))))));
        var uncountable = Rel(new Formula.Subscript(Name("aleph"), D(0)), FormulaRelationOperator.LessThan, Rank(A));
        var square = Eq(Rank(Call("Sq", Mu)), D(1));
        var cube = Eq(Call("Cube", Mu), Perp);
        var bound = All("x", A,
            Rel(Rank(Call("Range", Apply(Mu, x))), FormulaRelationOperator.LessThanOrEqual, D(1)));
        return And(Parens(comm), And(Parens(assoc), And(uncountable, And(square,
            And(cube, And(Parens(bound), Parens(NoEmbedding())))))));
    }

    private static Formula NoEmbedding()
    {
        var e = X("E");
        var i = X("I");
        var b = X("b");
        var nu = X("nu");
        var f = X("f");
        var x = X("x");
        var y = X("y");
        var offDiagonal = All("i", i, All("j", i, Implies(
            Rel(X("i"), FormulaRelationOperator.NotEqual, X("j")),
            Eq(Apply(nu, Apply(b, X("i")), Apply(b, X("j"))), D(0)))));
        var basis = Some("I", TypeAt("w"), Some("b", Call("Basis", i, K, e), offDiagonal));
        var multiplicative = All("x", A, All("y", A, Eq(Apply(f, Apply(Mu, x, y)),
            Apply(nu, Apply(f, x), Apply(f, y)))));
        var embedding = Some("f", Call("Lin", K, A, e), And(Call("Inj", f), Parens(multiplicative)));
        return All("E", TypeAt("v"), Instance(Call("AddCommGroup", e), Instance(Call("Module", K, e),
            All("nu", Call("Bilin", K, e), Implies(basis, Seq(Neg, Sp, Parens(embedding)))))));
    }
}
