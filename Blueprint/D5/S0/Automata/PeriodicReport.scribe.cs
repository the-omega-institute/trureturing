using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class PeriodicReportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/PeriodicReport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least output period and active residues determine the reporter size.",
        H("Exact state cost of periodic occurrence reporting"),
        Blocks(
            Paragraph(Text(
                "How much memory does a machine need to announce a binary pattern as it reads? "
                + "A hit at position t carries the label A(t). A miss gives the blank label. "
                + "Even a hit can be silent when its label is blank. The machine receives "
                + "one bit per step and has no external clock.")),
            Paragraph(Text(
                "Word denotes a finite list of bits. Machine(S,Y) has a fixed initial state "
                + "in S and two total functions on a state and a bit. They return the next "
                + "state and the current output in Y. Reachable(M) consists of the states "
                + "reached by finite words, including the initial state. The anonymous bracket "
                + "in each existence claim requires a finite enumeration of S. "
                + "The output type Y may be arbitrary.")),
            Paragraph(Text(
                "TraceCorrectNat requires the complete list of outputs on every input. "
                + "A hit means that w is a suffix of the bits read so far. The first "
                + "bit has position one. Overlaps count. The empty word matches after "
                + "every bit, and the machine emits nothing on empty input.")),
            Paragraph(Text(
                "The table starts at index zero. Write ZMod(q) for residues modulo q, "
                + "and val for the least nonnegative representative. The set in the "
                + "bound contains the residues a for which A(val(a)) differs from blank. "
                + "Each such residue counts once even if labels repeat. Subtraction "
                + "on natural numbers stops at zero.")),
            Entry("exact-minimum-nat", "exact_minimum_nat",
                "The exact minimum for a least-period output table",
                ExactMinimumNat(),
                "A prefix is useful if it ends the current history and completing it would "
                + "produce a nonblank label. Store the phase and the longest useful proper "
                + "prefix. Every shorter candidate is a suffix of this one. Reading a bit "
                + "preserves the scheduled finishing phase of each candidate it extends. "
                + "This gives one state per phase with no positive prefix and one per "
                + "positive proper prefix length and active finishing residue. "
                + "To realize a chosen prefix, pad it on the left with copies of the bit "
                + "opposite the first bit of the pattern. Completing the longer prefix "
                + "distinguishes different lengths. The least period separates phases "
                + "by a continuation ending in the pattern. An extra whole period of "
                + "padding ensures that this continuation emits an output even when "
                + "the pattern is empty. Thus every correct machine reaches at least "
                + "the displayed number of states, and the construction attains it."),
            Paragraph(Text(
                "For a table on residues, Correct requires the prescribed output after "
                + "every history and next bit, with the new length taken modulo q. "
                + "This is equivalent to full trace equality for the periodic extension. "
                + "Active(A,blank) consists of the residues where A differs from blank. "
                + "For a member e of this set, val(e) denotes its underlying residue.")),
            Entry("distinct-phase-minimum", "distinct_phase_minimum",
                "The exact minimum for distinct active labels",
                DistinctPhaseMinimum(),
                "Choose an active residue. A shift preserving the table must send "
                + "this residue to another active residue with the same label. "
                + "Injectivity on active residues forces the residue to remain "
                + "fixed, so the shift is zero. The cyclic minimum theorem now "
                + "gives attainment and the matching reachable-state lower bound."))));

    private static Formula ExactMinimumNat()
    {
        Formula q = V("q"), a = V("a"), k = V("k");
        Formula Period(Formula p) =>
            All("t", Nat(), Equal(
                Call("A", Seq(V("t"), Sp, Plus, Sp, p)),
                Call("A", V("t"))));

        var least = All("k", Nat(),
            Implies(Positive(k),
                Implies(Par(Period(k)), Le(q, k))));

        var active = Seq(OpenBrace,
            new Formula.Relation(a, FormulaRelationOperator.MemberOf, Call("ZMod", q)),
            Sp, Mid, Sp,
            new Formula.Relation(Call("A", Call("val", a)),
                FormulaRelationOperator.NotEqual, V("blank")),
            CloseBrace);
        var result = Minimum("TraceCorrectNat", active);

        return BindData(Nat(),
            Implies(Par(Period(q)), Implies(Par(least), result)));
    }

    private static Formula DistinctPhaseMinimum()
    {
        Formula a = V("A"), e = V("e"), f = V("f");
        var active = Call("Active", a, V("blank"));

        var nonempty = Positive(Call("card", active));
        var injective = All("e", active, All("f", active,
            Implies(
                Equal(Call("A", Call("val", e)),
                      Call("A", Call("val", f))),
                Equal(e, f))));

        return BindData(Call("ZMod", V("q")),
            Implies(Par(nonempty),
                Implies(Par(injective), Minimum("Correct", active))));
    }

    private static Formula Minimum(string correctness, Formula active)
    {
        var size = Seq(Lvert, Sp, V("w"), Rvert);
        var bound = Seq(V("q"), Sp, Plus, Sp, Par(Seq(size, Sp, Minus, Sp, D(1))),
            Sp, Cdot, Sp, Call("card", active));

        Formula Attainable(Formula n)
        {
            var ok = Call(correctness,
                V("w"), V("A"), V("blank"), V("M"));
            var count = Call("card", Call("Reachable", V("M")));
            var witness = And(ok, Equal(count, n));

            return Exists("S", TypeDomain(),
                Seq(F.Exists, Sp, OpenBracket, Call("Fintype", V("S")),
                    CloseBracket, Comma, Sp,
                    Exists("M", Call("Machine", V("S"), V("Y")),
                        Par(witness))));
        }

        var attained = Attainable(bound);
        var lower = All("n", Nat(),
            Implies(Par(Attainable(V("n"))),
                Le(bound, V("n"))));

        return Par(And(Par(attained), Par(lower)));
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
