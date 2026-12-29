using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ReporterIdentificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/ReporterIdentification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For nonsilent periodic tables either single-run test works iff the tail is unary.",
        H("When can a single run identify the initial state?"),
        Blocks(
            Paragraph(Text(
                "A binary pattern w is observed against a periodic table A with values "
                + "in the output type Y. Reading a bit at total length t emits A(t) "
                + "if the word so far ends in w, and blank otherwise. The empty "
                + "pattern always matches. There is no observation before the run.")),
            Paragraph(Text(
                "Two initial histories are equivalent when they have the same list "
                + "of outputs on every continuation. Preset asks for one word, possibly "
                + "empty, whose observations identify the initial equivalence class. "
                + "Adaptive allows a tree that chooses each bit from previous outputs "
                + "and stops within a uniform finite bound. Both use one copy without "
                + "resets. Write tail(w) for the word after removing its first bit, "
                + "with the empty word unchanged. A unary tail contains at most one "
                + "of the two bits true and false. This includes an empty tail.")),
            Entry("single-run", "adaptive_iff_preset_and_unary",
                "Feedback preserves feasibility for nonsilent periodic tables",
                Criterion(),
                "A fixed word gives a tree that ignores feedback. If the tail contains "
                + "both bits, either choice of the first bit loses a distinction. "
                + "Indeed, choose a suffix of the tail starting with the opposite bit. "
                + "Periodicity gives arbitrarily late active outputs, so the forced "
                + "prefix theorem supplies two different histories that agree on every "
                + "continuation beginning with the chosen bit. They follow the same "
                + "branch at every subsequent step. A tree stopping at the root also "
                + "fails. Conversely, when the tail is unary, every nonempty proper suffix "
                + "occurs earlier in that tail. At the least positive period the minimum "
                + "suite theorem therefore gives at most one test. Use the empty word "
                + "when that suite is empty."))));

    private static Formula Criterion()
    {
        var t = V("t");
        var periodic = All("t", Nat(), Equal(
            Call("A", Seq(t, Sp, Plus, Sp, V("q"))), Call("A", t)));
        var active = Exists("t", Nat(), new Formula.Relation(
            Call("A", t), FormulaRelationOperator.NotEqual, V("blank")));
        Formula Run(string name) => Call(name, V("w"), V("A"), V("blank"));
        var preset = Run("Preset");
        var tail = Call("tail", V("w"));
        Formula InTail(string bit) =>
            new Formula.Relation(V(bit), FormulaRelationOperator.MemberOf, tail);
        var unary = Seq(Neg, Sp, Par(And(InTail("true"), InTail("false"))));
        var result = Par(And(
            Par(new Formula.Logic(Run("Adaptive"), FormulaLogicOperator.Iff, preset)),
            Par(new Formula.Logic(preset, FormulaLogicOperator.Iff, unary))));
        return BindData(Nat(), Implies(Par(periodic), Implies(Par(active), result)));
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
