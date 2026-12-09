using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonDoubleSumsetPolynomialBoundDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result";
    private const string ProblemSlug = "nathanson-double-sumset-polynomial-bound";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/nathanson2025sumsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every admissible ordinary and restricted double-sumset size has a realization in [0, 32k⁴].",
        H("Polynomial bounds for Nathanson's double-sumset realizations"),
        Blocks(Describe.Lean(
            DescribeId.Create("nathanson-double-sumset-polynomial-bound-result"),
            DeclarationHandle.Create(Result),
            H("Ordinary and restricted double-sumset realizations"),
            StatementSource.FromAuthor(Disp(And(Endpoint(false), Endpoint(true)))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Problem 1 of arXiv:2603.15556v4, §4, p. 4 restates the coordinate-bound questions in Problems 6 and 7 of arXiv:2411.02365v5, §4, p. 11. Read the restricted equality in both versions as a cardinality equality. Ordinary sums allow repeated summands. Restricted sums require distinct elements of the same finite set.")),
                Paragraph(Text("The proof constructs explicit witnesses by choosing an interval and one extra point with the required deficit from the number of unordered summand pairs. The initial sets for ordinary k = 1 and restricted k = 2 are {0} and {0, 1}. The padding occupies separated ranges for sums of two base elements, mixed sums, and sums of two padding elements. Each new admissible unordered pair contributes a fresh sum, preserving the deficit within the quartic coordinate bound.")),
                Paragraph(Text("The Lean statement certifies the witness sizes, coordinate bound, and exact sumset counts. With binary input length L, the construction gives an O(L)-bit descriptor in O(L³) bit operations. Emitting the sorted explicit list costs O(L³ + kL) bit operations and requires Ω(kL) output bits. These bit-complexity bounds are established by the algorithm analysis."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved)))));

    private static Formula Endpoint(bool restricted)
    {
        var k = F.Id("k");
        var t = F.Id("t");
        var a = F.Id("A");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var minimum = Qualified("Nat", "sub", Qualified("Nat", "mul", D(2), k),
            D((byte)(restricted ? 3 : 1)));
        var maximum = Qualified("Nat", "choose", restricted ? k : Add(k, D(1)), D(2));
        var bound = Qualified("Nat", "mul", D(3, 2), Qualified("Nat", "pow", k, D(4)));
        var sums = restricted
            ? Qualified("NathansonP7", "restrictedDoubleSums", a)
            : Add(a, a);
        var witness = Bind(Exists, "A", Call("Finset", nat),
            And(Equal(Qualified("Finset", "card", a), k),
                And(new Formula.Relation(a, FormulaRelationOperator.SubsetOf,
                        Qualified("Finset", "Icc", D(0), bound)),
                    Equal(Qualified("Finset", "card", sums), t))));
        return Bind(Forall, "k", nat, Bind(Forall, "t", nat,
            Imp(Le(D((byte)(restricted ? 2 : 1)), k), Imp(Le(minimum, t), Imp(Le(t, maximum), witness)))));
    }

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Named(owner), Dot, Named(name)), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
}
