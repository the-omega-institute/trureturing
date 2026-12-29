using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ReporterPairDelayDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/ReporterPairDelay.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For nonconstant clocks, the longest phase agreement determines the worst pairwise delay.",
        H("How many bits distinguish two histories?"),
        Blocks(
            Paragraph(Text(
                "A binary pattern w is observed against a periodic schedule A with "
                + "outputs in Y. After a history of length t and j new input bits, "
                + "the jth observation is A(t + j) if w is a suffix of the history followed by those j bits "
                + "and blank otherwise. Times j range from one through the continuation length. An "
                + "empty pattern always matches. Occurrences may overlap.")),
            Paragraph(Text(
                "Two histories are distinguishable when some finite input gives different "
                + "observation lists. Delays(w,A,blank) contains zero and the least "
                + "distinguishing input length for each distinguishable pair. The input "
                + "may depend on the pair. IsGreatest(S,n) means that n belongs to S and "
                + "bounds every element of S from above. Word denotes all finite binary "
                + "words. Subtraction on natural numbers stops at zero.")),
            Paragraph(Text(
                "RotationLengths(A) contains n exactly when there exist natural starting indices a and b, "
                + "possibly zero, that give A(a + i) equal to A(b + i) for all i below n "
                + "and unequal values at i equal to n. Shifts that agree "
                + "forever contribute nothing. The positive period q need not be minimal. "
                + "Write mod(i,q) for the remainder of i upon division by q.")),
            Entry("constant", "constant_delay", "Constant active schedule",
                Constant(),
                "After length(w) bits, every match is determined entirely by the "
                + "continuation. The schedule is constant, so earlier observations alone "
                + "matter. For a pattern of length at least two the forced prefix theorem "
                + "applied to the tail obtained by deleting the first bit gives two histories separated precisely by "
                + "words starting with that tail. Shorter patterns give delay zero."),
            Entry("periodic", "periodic_delay", "Nonconstant periodic schedule",
                Periodic(),
                "If two phases agree on q minus one entries, their final entries "
                + "agree too because a full period has the same symbol counts at every "
                + "phase. Periodicity then forces agreement forever. Nonconstancy "
                + "supplies a mismatch, so a largest finite agreement C exists. Write "
                + "D for the larger of one and the pattern length. At each time from D "
                + "through D plus C choose an input of that length ending in w to reveal the corresponding "
                + "schedule entry. Equality on every input through that length therefore "
                + "forces the two shifts to agree from D onward, since any later first mismatch would exceed C. Earlier observations can "
                + "be checked on shorter prefixes. Conversely, align a maximizing pair "
                + "of phases a and b at time D using histories of lengths a + Dq − D "
                + "and b + Dq − D. Periodicity gives A(a + Dq + i) equal to A(a + i) and likewise for b. For a nonempty "
                + "pattern fill both histories with the bit opposite the first bit of "
                + "w. Before time D any match must start in a history with the wrong bit, "
                + "so both observations are blank. For "
                + "the empty pattern there are no earlier observations. From D through D + C − 1 matches depend only on the input and the schedule values agree. The first "
                + "disagreement is exposed by an input of length D plus C ending "
                + "in w, and no shorter input distinguishes the two histories."),
            Entry("single-marker", "single_marker_delay", "One nonblank residue",
                Marker(),
                "Start at r + 1 and r + 2. At offset q − 2 the second shift sees residue r while the first sees its cyclic predecessor, even for q equal to two. The shifts "
                + "agree for q minus two blank entries before only one sees the marker. "
                + "The general cap gives the rotation maximum. The same pairwise "
                + "argument therefore gives the claimed delay."))));

    private static Formula Schedule(Formula q) =>
        All("i", Nat(), Equal(Call("A", Seq(V("i"), Sp, Plus, Sp, q)), Call("A", V("i"))));

    private static Formula Diff(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);

    private static Formula Rotation(Formula n) =>
        Call("IsGreatest", Call("RotationLengths", V("A")), n);

    private static Formula Delay(Formula n) =>
        Call("IsGreatest", Call("Delays", V("w"), V("A"), V("blank")), n);

    private static Formula BaseDelay() => Call("max", D(1), Call("length", V("w")));

    private static Formula Cap() => Seq(V("q"), Sp, Minus, Sp, D(2));

    private static Formula Constant()
    {
        var active = Exists("n", Nat(), Diff(Call("A", V("n")), V("blank")));
        var delay = Delay(Seq(Call("length", V("w")), Sp, Minus, Sp, D(1)));
        return BindData(Implies(Par(Schedule(D(1))), Implies(Par(active), delay)));
    }

    private static Formula Periodic()
    {
        var different = Exists("a", Nat(), Exists("b", Nat(),
            Diff(Call("A", V("a")), Call("A", V("b")))));
        var delay = Delay(Seq(BaseDelay(), Sp, Plus, Sp, V("C")));
        var result = Exists("C", Nat(), Par(And(Rotation(V("C")),
            Par(And(Le(V("C"), Cap()), delay)))));
        return BindData(All("q", Nat(), Implies(Le(D(2), V("q")),
            Implies(Par(Schedule(V("q"))), Implies(Par(different), Par(result))))));
    }

    private static Formula Marker()
    {
        var q = V("q");
        var r = V("r");
        var valid = new Formula.Relation(r, FormulaRelationOperator.LessThan, q);
        var i = V("n");
        var nonblank = Diff(Call("A", i), V("blank"));
        var residue = Equal(Call("mod", i, q), r);
        var marked = All("n", Nat(), Par(new Formula.Logic(
            nonblank, FormulaLogicOperator.Iff, residue)));
        var result = Par(And(Rotation(Cap()),
            Delay(Seq(BaseDelay(), Sp, Plus, Sp, Par(Cap())))));
        return BindData(All("q", Nat(), All("r", Nat(), Implies(Le(D(2), q),
            Implies(valid, Implies(Par(Schedule(q)), Implies(Par(marked), result)))))));
    }

    private static Formula BindData(Formula body)
    {
        var table = Par(new Formula.TypeArrow(Nat(), V("Y")));
        var statement = All("blank", V("Y"), body);
        statement = All("A", table, statement);
        statement = All("w", V("Word"), statement);
        return Disp(All("Y", TypeDomain(), statement));
    }

    private static DocumentBlock Entry(
        string id, string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(statement),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);

    private static Formula V(string name) => F.Id(name);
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
