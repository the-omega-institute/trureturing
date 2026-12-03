using System.Linq;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyOneLocalGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional loss in the unique partial fiber", H("Directional loss in the unique partial fiber"),
        Blocks(
            Claim("johnson-ravi-twenty-one-eight-ten-thirteen", "close_eight_ten_thirteen",
                "Local bound at eight, ten and thirteen points", Closure(8),
                "The cardinality square bound and the slice matching bounds give the local deficit."),
            Claim("johnson-ravi-twenty-one-eleven", "close_remaining_eleven",
                "Exclusion at residue eleven", Closure(11),
                "At most sixteen nonzero shifts can attain overlap five."),
            Claim("johnson-ravi-twenty-one-twelve", "close_remaining_twelve",
                "Exclusion at residue twelve", Closure(12),
                "Saturated alignments force a common period of order three if the score exceeds the bound."),
            Claim("johnson-ravi-twenty-one-thirteen-complement", "close_remaining_thirteen_complement",
                "Exclusion at complement occupancy sixty-seven", Closure(13),
                "Complementation reduces the fiber to fourteen points in two seven-point slices."))));

    private static DocumentBlock.Describe Claim(string id, string name, string title, Formula statement,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula CubeProduct => Join(Times, V("Cube"), V("F"));
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula Loss(Formula points, Formula shift) =>
        Subtract(Card(points), Call("Overlap", points, shift));
    private static Formula Deficit(Formula count, Formula shifts, Formula points) =>
        Subtract(Multiply(count, Card(points)), Call("CountTriples", shifts, points));

    private static Formula Closure(long residue)
    {
        Formula a = V("A"), sSet = V("S"), c = V("C"), d = V("d");
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula Slices(long level) => Card(Call("Slice", c, N(level)));
        Formula onPlane = All(d, CubeProduct, If(InSet(d, sSet), Equal(Call("snd", d), N(0))));
        Formula inside = All(d, CubeProduct, If(InSet(d, sSet), AtMost(Loss(c, d), q)));
        Formula outside = All(d, CubeProduct, If(InSet(d, Join(Setminus, a, sSet)), AtMost(q, Loss(c, d))));
        Formula cap = All(d, CubeProduct, If(InSet(d, a), AtMost(Loss(c, d), N(7))));
        Formula prefix = Deficit(Card(sSet), sSet, c);
        Formula total = Deficit(N(21), a, c);
        Formula bound = Call("DeficitTwentyOne", Call("Residue", m));
        Formula[] common = [InSet(Tuple(s,m,q,f,low), V("ProfileRows")),
            Equal(Card(a), N(21)), Equal(Card(sSet), s), Join(Subseteq, sSet, a),
            Parenthesized(onPlane), Call("PartialPattern", s, m, Slices(0), Slices(1), Slices(2)),
            Parenthesized(outside)];
        Formula premises = residue == 8 ? And([.. common,
            Parenthesized(Or(Equal(m, N(8)), Equal(m, N(10)), Parenthesized(And(Equal(m, N(13)), Equal(Card(c), N(13))))))])
            : And([.. common, InSet(N(0), sSet), Parenthesized(inside), Parenthesized(cap),
                AtMost(low, prefix), AtMost(Add(prefix, Multiply(Subtract(N(21), s), q), N(2)), bound),
                AtMost(Add(total, N(2)), bound),
                residue == 13 ? Parenthesized(And(Equal(m, N(13)), Equal(Card(c), N(67)))) : Equal(m, N(residue))]);
        return All(Join(Comma, a, sSet, c), Finset(CubeProduct), All(Join(Comma, s, m, q, f, low), Nat,
            If(premises, residue == 8 ? AtMost(bound, total) : V("False"))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula N(long value) => Num(value);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Join(Formula separator, params Formula[] values) =>
        Seq(values.SelectMany((value, index) =>
            index == 0 ? new[] { value } : new[] { Sp, separator, Sp, value }).ToArray());
    private static Formula All(Formula variables, Formula type, Formula body) =>
        Seq(Forall, Sp, variables, Colon, Sp, type, Comma, Sp, body);
    private static Formula If(Formula premise, Formula conclusion) => Join(Implies, premise, conclusion);
    private static Formula And(params Formula[] clauses) => Join(Land, clauses);
    private static Formula Or(params Formula[] clauses) => Join(Lor, clauses);
    private static Formula Equal(Formula left, Formula right) => Join(Eq, left, right);
    private static Formula AtMost(Formula left, Formula right) => Join(Leq, left, right);
    private static Formula Less(Formula left, Formula right) => Join(Lt, left, right);
    private static Formula Add(params Formula[] terms) => Join(Plus, terms);
    private static Formula Subtract(Formula left, Formula right) =>
        Parenthesized(Join(Minus, left, right));
    private static Formula Multiply(Formula left, Formula right) => Join(Cdot, left, right);
    private static Formula InSet(Formula item, Formula set) => Join(InMacro, item, set);
    private static Formula Tuple(params Formula[] entries) => Parenthesized(Join(Comma, entries));
    private static Formula Finset(Formula type) => Call("Finset", type);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Prescribed(Formula i, Formula indices, Formula term) =>
        Seq(new Formula.Subscript(Sum, InSet(i, indices)), Sp, Parenthesized(term));
}
