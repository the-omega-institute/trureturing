using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class UniversalInsertionSpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/UniversalInsertionSpectrum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One regular host realizes every positive insertion-degree spectrum containing one.",
        H("A universal host for minimum insertion degrees"),
        Blocks(
            Paragraph(Text(
                "Write a for true and b for false. Vary the lengths of unary source words "
                + "while keeping the host language fixed. The spectrum records the first "
                + "stage at which each output can appear, over all ways to obtain it.")),
            Node("adjacent", "An adjacent pair", AdjacentFormula(),
                "The two copies of a must occur consecutively. Both surrounding words may be empty."),
            Node("host", "The fixed host language", HostFormula(),
                "Accept a word if it has no a or has a pair of consecutive copies of a. "
                + "A four-state automaton remembers whether it has seen no a, just read an "
                + "isolated a, left an isolated a behind, or already seen a pair."),
            Node("source", "A unary source", SourceFormula(),
                "Take one word consisting of n copies of a for every prescribed length n. "
                + "The set of lengths can be infinite."),
            Node("degrees", "Minimum positive degrees", DegreesFormula(),
                "In stage k the source is split into k factors and the host into k+1. "
                + "They alternate starting with the host. Empty factors are permitted. "
                + "A word contributes only its smallest positive stage."),
            Describe.Lean(
                DescribeId.Create("universal"),
                DeclarationHandle.Create(Prefix + "universal"),
                H("Every positive spectrum containing one occurs"),
                StatementSource.FromAuthor(UniversalFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "An output without an adjacent pair must have come from a pure b host. "
                        + "Inserting only copies of a cannot destroy an existing pair. Each "
                        + "source piece contributes at most one a, and inserting every a "
                        + "separately attains this bound. Thus n repetitions of ba have "
                        + "minimum degree n whenever n is prescribed.")),
                    Paragraph(Text(
                        "For an output containing a pair and at least one other a, remove "
                        + "an a outside the pair. What remains belongs to the host, and "
                        + "the removed letter is available because one is prescribed. "
                        + "With exactly two copies of a the host could not have supplied "
                        + "a pair as the source is nonempty. The length two source is "
                        + "therefore available, and the pair can be inserted together."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(name), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Words() => Call("List", F.Id("Bool"));
    private static Formula Sets() => Call("Set", Naturals());

    private static Formula AdjacentFormula()
    {
        var a = F.Id("true");
        var pair = Call("cons", a, Call("cons", a, F.Id("y")));
        return Disp(All("w", Words(), Iff(Call("adjacent", F.Id("w")),
            Exists("x", Words(), Exists("y", Words(),
                Equal(F.Id("w"), Call("append", F.Id("x"), pair)))))));
    }

    private static Formula HostFormula()
    {
        var w = F.Id("w");
        var condition = new Formula.Logic(new Formula.Not(Member(F.Id("true"), w)),
            FormulaLogicOperator.Or, Call("adjacent", w));
        return Disp(All("w", Words(), Iff(Member(w, F.Id("host")), condition)));
    }

    private static Formula SourceFormula()
    {
        var n = F.Id("n");
        var s = F.Id("S");
        var w = F.Id("w");
        var unary = Equal(w, Call("replicate", n, F.Id("true")));
        return Disp(All("S", Sets(), All("w", Words(),
            Iff(Member(w, Call("source", s)), Exists("n", Naturals(), And(Member(n, s), unary))))));
    }

    private static Formula DegreesFormula()
    {
        Formula a = F.Id("A"), b = F.Id("B"), k = F.Id("k"), j = F.Id("j"), w = F.Id("w");
        Formula Stage(Formula i) => Member(w, Call("fixedDegreeInsertion", i, a, b));
        var first = All("j", Naturals(), Implies(Less(D(0), j), Implies(Stage(j), AtMost(k, j))));
        var condition = And(Less(D(0), k), Exists("w", Words(), And(Stage(k), first)));
        return Disp(All("A", Call("Set", Words()), All("B", Call("Set", Words()),
            All("k", Naturals(), Iff(Member(k, Call("degrees", a, b)), condition)))));
    }

    private static Formula UniversalFormula()
    {
        Formula s = F.Id("S"), n = F.Id("n"), host = F.Id("host");
        var positive = All("n", Naturals(), Implies(Member(n, s), Less(D(0), n)));
        var realization = Equal(Call("degrees", Call("source", s), host), s);
        return Disp(And(Call("IsRegular", host), All("S", Sets(),
            Implies(Member(D(1), s), Implies(Seq(Open, positive, Close), realization)))));
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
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
