using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence;

internal sealed class HardinA185766RecurrenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/hardin2011a185766");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The seven-column trace-avoiding binary-array counts satisfy Hardin's order-14 recurrence.",
        H("Hardin's A185766 recurrence"),
        Blocks(
            Node("binary-array", "Binary arrays", "BinaryArray", BinaryArrayFormula(),
                "The OEIS A185766 NAME field states verbatim: Number of (n+1)X7 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace. Rows and columns are labeled, with open boundaries. BinaryArray n is a Matrix with row index Fin (n+1), column index Fin 7, and entry type Fin 2.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("block-trace", "Block trace", "blockTrace", BlockTraceFormula(),
                "The trace of a contiguous two-by-two block is the sum of its main diagonal entries. The val values of its two binary entries are cast from Nat to Int before addition.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("admissible", "Trace avoidance", "Admissible", AdmissibleFormula(),
                "An array is admissible when horizontally and vertically neighboring block traces differ. The vertical condition compares precisely the consecutive row origins i and k.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("count", "The count", "a", CountFormula(),
                "The count is Nat.card of the subtype of admissible arrays, cast into Int.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The printed recurrence", "claim", Disp(Iff(Name("claim"), ClaimBody())),
                "The OEIS A185766 FORMULA field states verbatim: `Empirical: a(n)=a(n-1)+54*a(n-2)+60*a(n-3)-400*a(n-4)-155*a(n-5)+924*a(n-6)-1220*a(n-7)-76*a(n-8)+1725*a(n-9)-642*a(n-10)-412*a(n-11)-88*a(n-12)+100*a(n-13)+40*a(n-14) for n>18`" +
                " The indices are natural numbers and all signed arithmetic is in Int. The bound n>18 is expressed as 19 ≤ n.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The recurrence is proved", "result", Disp(ClaimBody()),
                "Overlapping row pairs encode the literal arrays. Their continuation counts descend to 103 classes because every pair in a class has the same multiset of outgoing classes. Initial class multiplicities recover the literal count. Linearity extends the vector recurrence from n = 21, and scalar identities give the cases n = 19 and n = 20.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hardin185766"), ResolutionKind.Proved))), []));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("hardin185766-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula BinaryArrayFormula()
    {
        var n = V("n");
        return Disp(All(Equal(Call("BinaryArray", n),
            Call("Matrix", Call("Fin", Add(n, Num(1))), Call("Fin", Num(7)), Call("Fin", Num(2)))),
            ("n", Name("Nat"))));
    }

    private static Formula BlockTraceFormula()
    {
        var n = V("n"); var a = V("A"); var i = V("i"); var j = V("j");
        var first = CastInt(Call("val", Call("A", Call("castSucc", i), Call("castSucc", j))));
        var second = CastInt(Call("val", Call("A", Call("succ", i), Call("succ", j))));
        return Disp(All(Equal(Call("blockTrace", a, i, j), Add(first, second)),
            ("n", Name("Nat")), ("A", Call("BinaryArray", n)),
            ("i", Call("Fin", n)), ("j", Call("Fin", Num(6)))));
    }

    private static Formula AdmissibleFormula()
    {
        var n = V("n"); var a = V("A"); var i = V("i"); var k = V("k"); var j = V("j");
        var horizontal = Parenthesized(All(Ne(Call("blockTrace", a, i, Call("castSucc", j)),
            Call("blockTrace", a, i, Call("succ", j))),
            ("i", Call("Fin", n)), ("j", Call("Fin", Num(5)))));
        var vertical = Parenthesized(All(Imply(Equal(Add(Call("val", i), Num(1)), Call("val", k)),
            Ne(Call("blockTrace", a, i, j), Call("blockTrace", a, k, j))),
            ("i", Call("Fin", n)), ("k", Call("Fin", n)), ("j", Call("Fin", Num(6)))));
        return Disp(All(Iff(Call("Admissible", a), And(horizontal, vertical)),
            ("n", Name("Nat")), ("A", Call("BinaryArray", n))));
    }

    private static Formula CountFormula()
    {
        var n = V("n"); var a = V("A");
        var subtype = Seq(OpenBrace, a, Sp, Colon, Sp, Call("BinaryArray", n),
            Sp, Slash, Slash, Sp, Call("Admissible", a), CloseBrace);
        return Disp(All(Equal(Call("a", n), CastInt(new Formula.Apply(Qualified("Nat", "card"), [subtype]))),
            ("n", Name("Nat"))));
    }

    private static Formula ClaimBody()
    {
        var n = V("n");
        Formula rhs = Call("a", Sub(n, Num(1)));
        int[] coefficients = [54, 60, -400, -155, 924, -1220, -76, 1725, -642, -412, -88, 100, 40];
        for (var i = 0; i < coefficients.Length; i++)
        {
            var c = coefficients[i];
            var term = Mul(Num(c < 0 ? -c : c), Call("a", Sub(n, Num(i + 2))));
            rhs = c < 0 ? Sub(rhs, term) : Add(rhs, term);
        }
        return All(Imply(Rel(Num(19), FormulaRelationOperator.LessThanOrEqual, n),
            Equal(Call("a", n), rhs)), ("n", Name("Nat")));
    }

    private static Formula CastInt(Formula value) => Parenthesized(Seq(
        new Formula.Apply(Qualified("Nat", "cast"), [value]), Sp, Colon, Sp, Name("Int")));
    private static Formula Qualified(string owner, string name) => Seq(Name(owner), Dot, Name(name));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Name(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula V(string name) => F.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(Formula body, params (string Name, Formula Domain)[] variables)
    {
        for (var i = variables.Length - 1; i >= 0; i--)
            body = new Formula.Bind(FormulaQuantifier.ForAll,
                FormulaIdentifier.Create(variables[i].Name), variables[i].Domain, body);
        return body;
    }
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Equal(Formula x, Formula y) => Rel(x, FormulaRelationOperator.Equal, y);
    private static Formula Ne(Formula x, Formula y) => Rel(x, FormulaRelationOperator.NotEqual, y);
    private static Formula Imply(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Rel(Formula x, FormulaRelationOperator op, Formula y) => new Formula.Relation(x, op, y);
}
