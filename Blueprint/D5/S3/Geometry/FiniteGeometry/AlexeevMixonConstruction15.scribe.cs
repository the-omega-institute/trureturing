using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class AlexeevMixonConstruction15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15.";
    private static readonly LibraryNoteRef Construction =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/alexeevmixon2025forbidden");
    private static readonly LibraryNoteRef Hall =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/hall1938recurring");
    private static readonly LibraryNoteRef Singer =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/singer1938projective");

    private static readonly Formula K = F.Id("K"), L = F.Id("L"), A = F.Id("a");
    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Zero = F.D(0), One = F.D(1), Three = F.D(3);
    private static readonly Formula V = Add(Add(new Formula.Power(Call("card", K), F.D(2)), Call("card", K)), One);
    private static readonly Formula P = Call("characteristic", A);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact criterion and count for the coefficient triples in Construction 15.",
        H("Cubic recurrence coefficients for Singer difference sets"), Blocks(
            Paragraph(Text("Let K be a finite field of size q. The recurrence for a coefficient triple a starts at x(0) = x(1) = 0 and x(2) = 1, with x(n+3) = a₁ x(n+2) + a₂ x(n+1) + a₃ x(n). The polynomial characteristic(a) is X³ − a₁ X² − a₂ X − a₃. For v = q² + q + 1 the ordered pair of residues represented by ((b+r) mod v, b) has difference r. Its two entries belong to the zero set exactly when both displayed sequence values vanish.")),
            Node("criterion", "Classification by root classes", "success_iff_every_root_generates", Criterion(),
                "The coefficient triple succeeds if its zero indicator has period v and each nonzero residue has exactly one ordered difference representation by zeros. In each degree-three extension L of K, this is equivalent to every root being the value of a unit whose class generates the quotient of L units by the image of K units. The degree condition makes L finite. A base-field root either has no unit representative or gives the identity class in a quotient of order v > 1. Thus the root condition implies irreducibility, and the irreducible cubic has a root in L. Projective order is a further constraint on irreducible cubics. A finite-field computation outside Lean verifies that X³ + X + 1 has no root over K = GF(4) and that its roots in the cubic extension have projective order 7. Taking L = K makes the all-roots condition vacuously true. In the cubic extension the quotient has order v = 21, so order 7 is too small to generate it. The corresponding triple (0, 1, 1) therefore fails the recurrence criterion, showing that dropping the degree hypothesis breaks the equivalence."),
            Node("count", "Number of successful coefficient triples", "card_successful", Count(),
                "Successful(K) is the set of all triples in K cubed satisfying the same zero-period and ordered-difference conditions. The cyclic quotient contributes Euler's totient of its order as the number of generators. Every generator has q − 1 lifts, and each successful cubic has exactly three roots in the cubic extension. The displayed division is natural-number division and is exact."),
            Paragraph(Text("A zero period forces the companion operator to return as a scalar. Uniqueness of differences makes v the first positive return. A base-field root would place the normalized orbit in an affine plane with only q² points. In the irreducible case a full projective orbit gives one point in the intersection of two distinct zero planes, as in the Singer construction. Hall's reduced-cycle calculation gives the prime-field predecessor of the zero-pair count. The classification concerns triples of this recurrence. Classifying arbitrary cyclic perfect difference sets is a separate question."))), []));

    private static DocumentBlock Node(string id, string title, string name, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create("alexeev-mixon-construction-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Construction, Hall, Singer),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Criterion()
    {
        Formula n = F.Id("n"), r = F.Id("r"), b = F.Id("b"), x = F.Id("x"), u = F.Id("u");
        Formula periodic = All(n, N, IffOf(Eq(X(Add(n, V)), Zero), Eq(X(n), Zero)));
        Formula positions = And(Lt(b, V), And(Eq(X(b), Zero), Eq(X(Call("mod", Add(b, r), V)), Zero)));
        Formula differences = All(r, N, Imp(And(Lt(Zero, r), Lt(r, V)),
            Bind(Seq(Exists, Bang), b, N, positions)));
        Formula classOf = Call("unitClass", K, L, u);
        Formula root = All(x, L, Imp(Eq(Call("aeval", x, P), Zero),
            Bind(Exists, u, Units(L), And(Eq(Call("val", u), x),
                Eq(Call("zpowers", classOf), Named("top"))))));
        Formula iff = IffOf(And(periodic, differences), root);
        return Base(All(L, Named("Type"), Seq(Instance("Field", L), Instance("Algebra", K, L),
            All(A, Seq(K, Sp, Times, Sp, K, Sp, Times, Sp, K),
                Imp(Eq(Call("finrank", K, L), Three), iff)))));
    }

    private static Formula Count() => Base(Eq(Call("card", Call("Successful", K)),
        new Formula.Fraction(Seq(Paren(MinusOf(Call("card", K), One)), Sp, Cdot, Sp, Call("totient", V)), Three)));

    private static Formula X(Formula n) => Call("seq", A, n);
    private static Formula Base(Formula body) =>
        All(K, Named("Type"), Seq(Instance("Field", K), Instance("Fintype", K), body));
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, Call(name, args), CloseBracket, Comma, Sp);
    private static Formula Units(Formula field) => new Formula.Power(field, Times);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Paren(Formula term) => Seq(Open, term, Close);
    private static Formula Bind(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, body);
    private static Formula All(Formula variable, Formula type, Formula body) => Bind(Forall, variable, type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula MinusOf(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.And, Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, Paren(b));
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Iff, Paren(b));
}
