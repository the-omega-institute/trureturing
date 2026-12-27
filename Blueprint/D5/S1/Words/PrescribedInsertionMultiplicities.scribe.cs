using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class PrescribedInsertionMultiplicitiesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/PrescribedInsertionMultiplicities.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite list of higher insertion degrees can prescribe the exact number of exceptional words.",
        H("Prescribing the multiplicities of minimum insertion degrees"),
        Blocks(
            Paragraph(Text(
                "Write a for true and b for false. The minimum of an output word is its "
                + "first positive insertion stage over every host and all decompositions, "
                + "including those with empty factors. A degree can appear several times "
                + "in the list because different output words may have the same minimum.")),
            Describe.Lean(
                DescribeId.Create("prescribe"),
                DeclarationHandle.Create(Prefix + "prescribe"),
                H("Exactly the prescribed words need more than one piece"),
                StatementSource.FromAuthor(Prescription()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a unary source of length m. Represent a word by the m lengths of "
                        + "its runs of a separated by m−1 copies of b. Zero lengths are allowed. "
                        + "The sum Y of the output lengths is twice the square of m plus "
                        + "the list length N times the spacing 2m+1. Write Icc for the inclusive "
                        + "interval of natural numbers and ncard for finite cardinality.")),
                    Paragraph(Text(
                        "Place one target for each list position. Start every coordinate at 2m "
                        + "and distribute N units of size 2m+1 between the first two coordinates, "
                        + "moving one unit to the first at each position. Among the possible "
                        + "predecessors of a target, keep exactly one whose difference from "
                        + "the target has the requested number of positive coordinates. "
                        + "Keep all hosts outside these regions.")),
                    Paragraph(Text(
                        "For any other output delete m letters from a single run. If that host "
                        + "is excluded by a target, the deleted coordinate exceeded the target "
                        + "there, since the two output sums agree. Every other run is long enough "
                        + "for the deletion. Deleting from another run preserves the excess. "
                        + "A second target cannot interfere because each would have its first "
                        + "coordinate within m of that of the output.")),
                    Paragraph(Text(
                        "The resulting stage equivalence places each exceptional word f(t) "
                        + "first at degree r(t). All remaining words in the prescribed class "
                        + "appear at stage one. Counting weak compositions of Y and removing "
                        + "the N distinct targets gives the exact first-stage count. "
                        + "An empty list removes no words."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-spectra"),
                DeclarationHandle.Create(Prefix + "finite_spectra"),
                H("Finite universality with a unary singleton source"),
                StatementSource.FromAuthor(Universality()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "List the elements of the requested set other than one, each once. "
                    + "Choose m at least two and at least every entry. The previous construction "
                    + "realizes the entire set, including the singleton containing one."))),
                DescribeRole.Theorem))));

    private static Formula Prescription()
    {
        Formula m = V("m"), n = V("N"), r = V("r"), b = V("B"), f = V("f");
        Formula t = V("t"), w = V("w"), v = V("v"), k = V("k");
        var index = Call("Fin", n);
        var y = Add(Mul(D(2), new Formula.Power(m, D(2))), Mul(Par(Add(Mul(D(2), m), D(1))), n));
        var src = Call("replicate", m, V("true"));
        var alphabet = Seq(OpenBrace, src, CloseBrace);
        Formula Stage(Formula d) => Call("fixedDegreeInsertion", d, alphabet, b);
        Formula Copies(Formula word, string letter) => Call("count", V(letter), word);
        Formula Profile(Formula word) => And(Equal(Copies(word, "true"), y),
            Equal(Copies(word, "false"), Sub(m, D(1))));
        var rt = Call("r", t);
        var ft = Call("f", t);
        var bounds = All("t", index, Par(And(AtMost(D(2), rt), AtMost(rt, m))));
        var pairs = All("v", b, Par(And(Equal(Add(Copies(v, "true"), m), y),
            And(Equal(Copies(v, "false"), Sub(m, D(1))),
                Equal(Call("spectrum", src, v), Call("Icc", D(1), m))))));
        var constraint = All("t", index, Par(Implies(Equal(w, ft), AtMost(rt, k))));
        var stages = All("k", Nat(), Implies(Less(D(0), k), All("w", Word(),
            Par(Iff(Member(w, Stage(k)), Par(And(Profile(w), constraint)))))));
        var count = Equal(Call("ncard", Stage(D(1))),
            Sub(Call("choose", Sub(Par(Add(Par(y), m)), D(1)), Sub(m, D(1))), n));
        var next = Add(k, D(1));
        var newWords = Seq(OpenBrace, w, Sp, InMacro, Sp, Word(), Sp, Mid, Sp,
            And(Member(w, Stage(next)), Seq(Neg, Sp, Par(Member(w, Stage(k))))), CloseBrace);
        var positions = Seq(OpenBrace, t, Sp, InMacro, Sp, index, Sp, Mid, Sp,
            Equal(rt, next), CloseBrace);
        var higher = All("k", Nat(), Implies(Less(D(0), k),
            Equal(Call("ncard", newWords), Call("ncard", positions))));
        var spectrum = Equal(Call("degrees", alphabet, b), Call("insert", D(1), Call("range", r)));
        var result = AllOf(Call("Finite", b), Call("Nonempty", b), Par(pairs),
            Call("Injective", f), Par(All("t", index, Par(Profile(ft)))), Par(stages), count, Par(higher), spectrum);
        var witnesses = Exists("B", Hosts(), Exists("f", Arrow(index, Word()), Par(result)));
        var claim = All("r", Arrow(index, Nat()), Implies(Par(bounds), witnesses));
        return Disp(All("m", Nat(), All("N", Nat(), Implies(AtMost(D(2), m), claim))));
    }

    private static Formula Universality()
    {
        Formula s = V("S"), m = V("m"), b = V("B");
        var a = Seq(OpenBrace, Call("replicate", m, V("true")), CloseBrace);
        var conclusion = AllOf(AtMost(D(2), m), Call("Finite", b),
            Call("Nonempty", b), Equal(Call("degrees", a, b), s));
        var witnesses = Exists("m", Nat(), Exists("B", Hosts(), Par(conclusion)));
        return Disp(All("S", Call("Set", Nat()), Implies(Call("Finite", s),
            Implies(Member(D(1), s), Implies(Par(All("k", s, Less(D(0), V("k")))), witnesses)))));
    }

    private static Formula AllOf(params Formula[] terms)
    {
        var result = terms[^1];
        for (var i = terms.Length - 2; i >= 0; i--)
            result = And(terms[i], result);
        return result;
    }
    private static Formula V(string name) => F.Id(name);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula Word() => Call("List", V("Bool"));
    private static Formula Hosts() => Call("Set", Word());
    private static Formula Arrow(Formula a, Formula b) => Par(new Formula.TypeArrow(a, b));
    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Member(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
