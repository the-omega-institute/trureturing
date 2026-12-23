using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveCircle;

internal sealed class CayleyGroupLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), r = F.Id("r"), s = F.Id("s");
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), x = F.Id("x"), y = F.Id("y");
        Formula one = D(1);
        Formula product = Call("projectiveMul", p, q, r, s);
        Formula first = Nonzero(p, q), second = Nonzero(r, s);
        Formula sameImage = And(Equiv(X(p, q), X(r, s)), Equiv(Y(p, q), Y(r, s)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The product of integer pairs, the Cayley map to the rational circle, its fibers and its range.",
            H("Group law and Cayley map on the rational projective line"),
            Blocks(
                Paragraph(Text("A pair (p, q) stands for the Gaussian integer q + ip. The product of (p, q) and (r, s) is the pair (ps + qr, qs - pr). The Cayley coordinates are X = (q squared - p squared) / (p squared + q squared) and Y = 2pq / (p squared + q squared). A fraction here has a positive denominator, and there is one further value called undefined, taken by both coordinates at the zero pair. Equivalence of fractions is equality of rational numbers by cross multiplication, and undefined is equivalent only to itself.")),
                Paragraph(Text("The theorem D5/S3/Quantum/AURICOmega/OmegaCircleClosure.cayley_circle_unit places the image of every nonzero pair on the unit circle. Together with the closure, composition, fiber and range statements below, it says that the Cayley map is a bijective homomorphism from projective classes of nonzero pairs onto the rational unit circle.")),
                Law("nonzero-product", "projective_mul_nonzero", "Nonzero pairs are closed under multiplication",
                    All(["p", "q", "r", "s"], "Z", If(first, If(second, Nonzero(Call("fst", product), Call("snd", product))))),
                    "The squared norm of the product is the product of the squared norms, so it is positive. Here fst and snd name the two coordinates p and q of a pair."),
                Law("commutative-product", "projective_mul_comm", "Multiplication of pairs is commutative",
                    All(["a", "b"], "Pairs", Equal(Mul(a, b), Mul(b, a))),
                    "The equality holds coordinatewise for integer pairs, before passing to projective classes."),
                Law("associative-product", "projective_mul_assoc", "Multiplication of pairs is associative",
                    All(["a", "b", "c"], "Pairs", Equal(Mul(Group(Mul(a, b)), c), Mul(a, Group(Mul(b, c))))),
                    "Expanding both sides gives the same four signed products in each coordinate."),
                Law("square-composition", "projective_mul_square", "Squaring is multiplicative",
                    All(["a", "b"], "Pairs", Equal(Mul(Group(Mul(a, b)), Group(Mul(a, b))), Mul(Group(Mul(a, a)), Group(Mul(b, b))))),
                    "The square of (p, q) is the pair (2pq, q squared - p squared). The equality is therefore the integer composition law for the two Cayley numerators."),
                Law("circle-composition", "cayley_compose", "The Cayley map is multiplicative",
                    All(["p", "q", "r", "s"], "Z", And(
                        Equiv(X(Call("fst", product), Call("snd", product)), Sub(Mul(X(p, q), X(r, s)), Mul(Y(p, q), Y(r, s)))),
                        Equiv(Y(Call("fst", product), Call("snd", product)), Add(Mul(Y(p, q), X(r, s)), Mul(X(p, q), Y(r, s)))))),
                    "The square of a product is the product of squares, and squared norms multiply. If one pair is zero, both sides are undefined and equivalent."),
                Law("projective-fibers", "cayley_equivalent_iff", "Fibers are projective classes",
                    All(["p", "q", "r", "s"], "Z", If(first, If(second, new Formula.Logic(
                        Group(sameImage), FormulaLogicOperator.Iff, Call("ProjectivelyEquivalent", p, q, r, s))))),
                    "Projective equivalence means that both pairs are nonzero and ps = rq. From equal coordinates one recovers the ratios of q squared and pq to the squared norm, which determine the pair up to a common factor."),
                Law("circle-range", "cayley_surjective", "Every rational point of the circle is attained",
                    All(["x", "y"], "Q", If(Equiv(Add(Mul(x, x), Mul(y, y)), one), new Formula.BindMany(FormulaQuantifier.Exists,
                        [Bound("p", "Z"), Bound("q", "Z")],
                        And(first, And(Equiv(X(p, q), x), Equiv(Y(p, q), y)))))),
                    "Write x = a/n and y = b/n. If n + a is nonzero the pair (b, n + a) works. Otherwise the point is (-1, 0) and comes from (1, 0). The circle equation excludes the undefined value, so x and y range over the rational numbers.", true))));
    }

    private static Formula X(Formula left, Formula right) => Call("X", left, right);
    private static Formula Y(Formula left, Formula right) => Call("Y", left, right);
    private static Formula Nonzero(Formula left, Formula right) => Group(
        new Formula.Logic(Ne(left, D(0)), FormulaLogicOperator.Or, Ne(right, D(0))));
    private static Formula Group(Formula body) => Seq(Open, body, Close);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula.BoundVariable Bound(string name, string type) =>
        new(FormulaIdentifier.Create(name), Type(type));
    private static Formula Type(string type) => type.Length == 1
        ? Seq(Mathbb, Grp(F.Id(type))) : F.Id(type);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string[] variables, string type, Formula body) =>
        Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. variables.Select(name => Bound(name, type))], body));

    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Equiv(Formula left, Formula right) =>
        Call("Equivalent", left, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement, string commentary, bool cited = false) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{selector}"),
            H(title),
            StatementSource.FromAuthor(statement),
            cited
                ? AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Algebra/conrad2026linearcharacters"))
                : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(commentary))),
            DescribeRole.Theorem);
}
