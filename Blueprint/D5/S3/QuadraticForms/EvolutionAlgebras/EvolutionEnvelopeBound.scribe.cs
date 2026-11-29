using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class EvolutionEnvelopeBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every commutative algebra of dimension n at least four over any field has an evolution "
            + "envelope of dimension at most n(n+1)/2 minus one.",
        H("An improved evolution-envelope bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("evolution-envelope-bound"),
            DeclarationHandle.Create(Prefix + "result"),
            H("One dimension below the triangular bound"),
            StatementSource.FromAuthor(Disp(BoundFormula())),
            AssessedProvenance.FromRepo(Source, Survey),
            Blocks(
                Paragraph(Text("Let K be any field and let A be an n-dimensional K-vector space "
                    + "with any commutative bilinear product. The formula quantifies over the "
                    + "field and vector-space universes independently. It gives a finite "
                    + "coordinate space E with a bilinear product, an actual natural basis "
                    + "whose distinct basis vectors have zero product, and an injective linear "
                    + "map f preserving products. The span of all products in E lies in "
                    + "the range of f, so this range is an ideal.")),
                Paragraph(Text("Costoya, Fernández Ouaridi and Viruel construct envelopes "
                    + "from off-diagonal expansions in Theorem 3.5. Their formula for the "
                    + "minimum in Corollary 3.6 optimizes over bases. For n at least five, "
                    + "split A into spaces "
                    + "of dimensions 2 and n minus 2. The map taking a pair from the second "
                    + "space to the sum of its cross products with the two basis vectors "
                    + "of the first has a nonzero kernel because 2(n minus 2) exceeds n.")),
                Paragraph(Text("A dependent kernel pair gives a zero product of two independent "
                    + "vectors. "
                    + "An independent kernel pair gives two disjoint pairs with opposite products "
                    + "in an adapted basis.")),
                Paragraph(Text("In dimension four a zero product of independent vectors again suffices. "
                    + "Otherwise, "
                    + "the kernel of multiplication by any nonzero vector lies in its own line. "
                    + "Every such multiplication has rank at least three. If multiplication by v "
                    + "is invertible, choose u independent of v and let T be the inverse of "
                    + "multiplication by v composed with multiplication by u. Put U equal to "
                    + "the span of u and v. If x and T(x) were dependent modulo U for every x, "
                    + "two independent quotient directions would force T to preserve U. The "
                    + "induced quotient map would be scalar, say lambda. Multiplication by "
                    + "u minus lambda times v would then have rank at most two. Thus some "
                    + "x and T(x) are independent modulo U, and the products of u with x "
                    + "and v with minus T(x) are opposite.")),
                Paragraph(Text("If no multiplication is invertible, the kernel condition forces all "
                    + "squares to vanish. There is a nonzero linear relation among the six mixed "
                    + "basis products. Relabel the basis so that the coefficient a of the first "
                    + "pair is nonzero, and write the other coefficients b, c, d, e, f in "
                    + "lexicographic pair order. The product of e0 + (d/a)e2 + (e/a)e3 with "
                    + "a e1 + b e2 + c e3 leaves just a residual multiple of e2 times e3 "
                    + "in the relation. Its coefficient is nonzero under the assumption of "
                    + "nonzero independent products. These two pairs form an independent quadruple.")),
                Paragraph(Text("In either dimension range, an independent zero-product pair saves one "
                    + "pair term. For two disjoint opposite products on independent vectors, "
                    + "one linear form with values 1, 1, 1, and minus 1 "
                    + "on the four vectors represents both products. Subtract its contribution "
                    + "from the remaining pair values and use the ordinary pair terms for "
                    + "that residual. The n original coordinates supply the diagonal entries "
                    + "after the form contributions are removed. The construction works in "
                    + "characteristic two as well.")),
                Paragraph(Text("For every field and every dimension n at least four, the "
                    + "minimum evolution-envelope dimension is strictly below n(n+1)/2. "
                    + "This gives the negative answer in that range to Question 3.7 and to "
                    + "the attainment sentence of survey Question 42. In dimension four the bound is nine "
                    + "for arbitrary fields and products."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("cfv-2026-evolution-envelope-attainment"), ResolutionKind.Proved)))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula TypeAt(string level) => new Formula.Subscript(Named("Type"), X(level));
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(Parens(premise), FormulaLogicOperator.Implies, conclusion);
    private static Formula Linear(Formula domain, Formula codomain) =>
        Call("LinearMap", X("K"), domain, codomain);
    private static Formula Product(Formula space) => Linear(space, Linear(space, space));

    private static Formula BoundFormula()
    {
        Formula k = X("K"), a = X("A"), n = X("n"), e = X("E"), f = X("f");
        Formula x = X("x"), y = X("y");
        Formula bound = Seq(new Formula.Fraction(Seq(n, Parens(Seq(n, Plus, D(1)))), D(2)), Minus, D(1));
        Formula commutative = All("x", a, All("y", a, Equal(Apply(Mu, x, y), Apply(Mu, y, x))));
        Formula homomorphism = All("x", a, All("y", a,
            Equal(Apply(f, Apply(Mu, x, y)), Apply(Nu, Apply(f, x), Apply(f, y)))));
        Formula conditions = And(Call("IsEvolutionAlgebra", Nu), And(Call("Injective", f),
            And(Parens(homomorphism), And(AtMost(Call("square", Nu), Call("range", f)),
                AtMost(Call("finrank", k, e), bound)))));
        Formula envelope = Some("I", Named("Type"),
            Instance(Call("Fintype", X("I")),
                Seq(Named("let"), Sp, e, Sp, Colon, Eq, Sp, X("I"), Sp, To, Sp, k, Comma, Sp,
                    Seq(Exists, Sp, Nu, Sp, Colon, Sp, Product(e), Comma, Sp,
                        Some("f", Linear(a, e), conditions)))));
        Formula dimensions = All("n", Seq(Mathbb, Grp(X("N"))),
            Implies(Equal(Call("finrank", k, a), n), Implies(AtMost(D(4), n), envelope)));
        Formula product = Seq(Forall, Sp, Mu, Sp, Colon, Sp, Product(a), Comma, Sp,
            Implies(commutative, dimensions));
        Formula space = All("A", TypeAt("v"), Instance(Call("AddCommGroup", a),
            Instance(Call("Module", k, a), Instance(Call("FiniteDimensional", k, a), product))));
        return All("K", TypeAt("u"), Instance(Call("Field", k), space));
    }
}
