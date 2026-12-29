using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ReporterTestSuiteDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/ReporterTestSuite.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Silence, repeated suffixes and the least period determine the fewest tests.",
        H("Identifying a periodic reporter with a fixed set of inputs"),
        Blocks(
            Paragraph(Text(
                "A test starts from an unknown history and reads a binary word. Each "
                + "bit produces one output. After history u and the first j new bits, "
                + "the output is A(length(u) + j) when the pattern w ends here and "
                + "blank otherwise. Indices j start at one. Matches may overlap. "
                + "The empty pattern matches at every step.")),
            Paragraph(Text(
                "Word denotes the finite binary words. Finset(Word) denotes finite sets "
                + "of these words. Each input in a set S runs on a fresh copy of the same "
                + "history. TestSuite(w,A,blank,S) means that two histories with identical "
                + "output lists for every input in S have identical output lists for "
                + "all finite continuations. The cost card(S) counts inputs.")),
            Paragraph(Text(
                "Write tail(w) for w without its first bit, or the empty word if w is "
                + "empty. L(t) is the greatest length of a nonempty suffix of t that "
                + "also starts earlier in t, with zero as the default. Occurrences "
                + "may overlap. The function ite takes a condition and returns its "
                + "second argument if the condition holds and its third otherwise. "
                + "Subtraction of natural numbers stops at zero.")),
            Paragraph(Text(
                "Suffix(y,t) means that t ends with y. Nonempty(y) excludes the empty "
                + "word. Forces(w,A,blank,y) means there exist histories u and v "
                + "such that for every input x their complete output lists differ "
                + "exactly when x starts with y.")),
            Entry("forced-iff-active", "forced_iff_active",
                "When a suffix forces a test prefix",
                Forced(),
                "The schedule need not be periodic. If every label from time "
                + "length(w) onward is blank, no match can give a nonblank output. "
                + "Even the input y cannot distinguish any histories in that case. "
                + "Otherwise write the pattern as its first bit, an intervening word and y. "
                + "Choose the padding length so that completing y gives an active output. "
                + "Pad with copies of the bit opposite the first bit of the pattern, "
                + "then append the part of the pattern before y. Flip the first bit of "
                + "that part in the second history. No match can begin inside the padding. "
                + "A later start behaves identically in both runs. A match starting at "
                + "the flipped bit occurs only in the first run, just when y ends."),
            Entry("minimum-tests", "minimum_tests",
                "The least number of tests and a suite attaining it",
                MinimumTests(),
                "When all labels are blank, every history has the same behavior. "
                + "Otherwise periodicity gives a nonblank label at some time at least "
                + "length(w). Every nonempty suffix of the tail must begin some test. "
                + "Suffixes maximal under the prefix order need different tests. "
                + "A suffix extends to a longer suffix as a prefix exactly when it "
                + "occurs earlier. Every shorter suffix of a repeated suffix repeats too. "
                + "Thus the maximal lengths run from L plus one through the tail length. "
                + "These tests see every possible match involving an earlier bit. "
                + "For a constant clock, this family suffices even when it is empty. "
                + "For a nonconstant clock, histories in different phases require at "
                + "least one test. To separate all such phases, extend the tests by "
                + "q blocks ending in w, each of length q times length(w) plus one. "
                + "If the clock is nonconstant and there are "
                + "no forced prefixes, use the concatenated blocks as one test. "
                + "Block ends visit every residue, revealing the entire table rotation. "
                + "This suite therefore attains the lower bound."))));

    private static Formula Forced()
    {
        Formula a = V("A"), w = V("w"), y = V("y");
        var active = Exists("n", Nat(), Par(And(
            Le(Call("length", w), V("n")),
            new Formula.Relation(Call("A", V("n")),
                FormulaRelationOperator.NotEqual, V("blank")))));
        var result = new Formula.Logic(Call("Forces", w, a, V("blank"), y),
            FormulaLogicOperator.Iff, Par(active));
        var conclusion = All("y", V("Word"),
            Implies(Call("Suffix", y, Call("tail", w)),
                Implies(Call("Nonempty", y), Par(result))));
        var tableType = Par(new Formula.TypeArrow(Nat(), V("Y")));
        var statement = All("blank", V("Y"), conclusion);
        statement = All("A", tableType, statement);
        statement = All("w", V("Word"), statement);
        return Disp(All("Y", TypeDomain(), statement));
    }

    private static Formula MinimumTests()
    {
        Formula q = V("q"), a = V("A"), k = V("k");
        Formula Period(Formula p) =>
            All("t", Nat(), Equal(
                Call("A", Seq(V("t"), Sp, Plus, Sp, p)),
                Call("A", V("t"))));
        var least = All("k", Nat(),
            Implies(Positive(k), Implies(Par(Period(k)), Le(q, k))));
        var silent = All("t", Nat(), Equal(Call("A", V("t")), V("blank")));
        var phase = Call("ite",
            new Formula.Relation(D(1), FormulaRelationOperator.LessThan, q),
            D(1), D(0));
        var tail = Call("tail", V("w"));
        var count = Seq(Call("length", tail), Sp, Minus, Sp, Call("L", tail));
        var bound = Call("ite", Par(silent), D(0), Call("max", phase, count));
        Formula Attainable(Formula n) =>
            Exists("S", Call("Finset", V("Word")),
                Par(And(Call("TestSuite", V("w"), a, V("blank"), V("S")),
                    Equal(Call("card", V("S")), n))));
        var lower = All("n", Nat(),
            Implies(Par(Attainable(V("n"))), Le(bound, V("n"))));
        var result = Par(And(Par(Attainable(bound)), Par(lower)));
        return BindData(Nat(),
            Implies(Par(Period(q)), Implies(Par(least), result)));
    }

    private static Formula BindData(Formula tableDomain, Formula body)
    {
        var tableType = Par(new Formula.TypeArrow(tableDomain, V("Y")));
        var statement = All("blank", V("Y"), body);
        statement = All("A", tableType, statement);
        statement = All("w", V("Word"), statement);
        statement = Implies(Positive(V("q")), statement);
        statement = All("q", Nat(), statement);
        statement = All("Y", TypeDomain(), statement);

        return Disp(statement);
    }

    private static DocumentBlock Entry(
        string id, string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(statement),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);

    private static Formula V(string name) => F.Id(name);
    private static Formula Positive(Formula x) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThan, x);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula TypeDomain() => Seq(Operatorname, Grp(V("Type")));
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll,
            FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
