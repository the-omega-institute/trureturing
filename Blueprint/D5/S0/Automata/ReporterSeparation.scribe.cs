using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ReporterSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/ReporterSeparation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal state counts and pairwise delays allow linear or quadratic identification depth.",
        H("Changing the first bit changes the cost of identification"),
        Blocks(
            Paragraph(Text(
                "A binary pattern w and a table A with entries in Y are known. Single(q,p,A,blank) "
                + "means that A has period q and A(i) differs from blank exactly when i and p "
                + "are congruent modulo q. After an unknown finite binary history u, input bit j "
                + "reveals A(length(u) + j) if the word so far ends in w, and blank otherwise. "
                + "New bits are numbered from one. The empty pattern always matches.")),
            Paragraph(Text(
                "The target is the initial residual, the function taking every continuation to "
                + "its output list. A successful experiment separates any two histories with "
                + "different residuals. An adaptive experiment chooses each bit or stops according "
                + "to earlier observations. A preset experiment fixes one word before any observation. "
                + "Cost counts input bits. A worst-case bound applies to every actual history. "
                + "All numbers are natural and subtraction stops at zero.")),
            Paragraph(Text(
                "StateDelay(w,A,blank,s,h) asserts two exact values. The least number of "
                + "reachable states of any finite Mealy machine giving the required traces is s. "
                + "The greatest shortest distinguishing length over inequivalent pairs of histories "
                + "is h, adjoining zero to include the empty case. Each pair may use its own input. "
                + "DepthLeast(w,A,blank,k) says that the minimum adaptive worst-case cost and "
                + "the shortest preset length both equal k.")),
            Paragraph(Text(
                "Write replicate(q,false) for q zeros and needle(true,false,q − 1) for a one "
                + "followed by q minus one zeros. At period four each model has seven states "
                + "and worst pair delay six. Identifying an unknown initial residual takes six "
                + "bits for 0000 and seventeen for 1000.")),
            Entry("separation", "separation", "Two patterns of length equal to the period",
                Statement(),
                "A smaller positive period would move the unique marked residue. Hence the "
                + "least period is q and the exact state count adds q minus one proper prefix "
                + "states to the q phases. The worst pair delay adds q minus two to the pattern "
                + "length for either word. The constant-pattern identification theorem gives "
                + "that same length bound for the first word. For the second word, stepping by "
                + "the pattern length keeps the phase fixed, so the orbit size is one. The "
                + "identification theorem adds q minus two extra bits to q squared minus one. "
                + "The resulting depth is strictly larger for every q at least two."))));

    private static Formula Statement()
    {
        var q = V("q");
        var a = V("A");
        var blank = V("blank");
        var w = Call("replicate", q, V("false"));
        var v = Call("needle", V("true"), V("false"), Seq(q, Sp, Minus, Sp, D(1)));
        var states = Seq(D(2), Sp, Cdot, Sp, q, Sp, Minus, Sp, D(1));
        var delay = Seq(D(2), Sp, Cdot, Sp, q, Sp, Minus, Sp, D(2));
        var longer = Seq(q, Sp, Cdot, Sp, q, Sp, Plus, Sp, q, Sp, Minus, Sp, D(3));
        var less = new Formula.Relation(delay, FormulaRelationOperator.LessThan, longer);
        var body = Par(And(Call("DepthLeast", v, a, blank, longer), less));
        body = Par(And(Call("DepthLeast", w, a, blank, delay), body));
        body = Par(And(Call("StateDelay", v, a, blank, states, delay), body));
        return UnderMarker(Par(And(Call("StateDelay", w, a, blank, states, delay), body)));
    }

    private static Formula UnderMarker(Formula conclusion)
    {
        var marker = Call("Single", V("q"), V("p"), V("A"), V("blank"));
        var body = Implies(marker, Implies(Le(D(2), V("q")), conclusion));
        body = All("blank", V("Y"), body);
        body = All("A", Par(new Formula.TypeArrow(Nat(), V("Y"))), body);
        body = All("p", Nat(), body);
        body = All("q", Nat(), body);
        return Disp(All("Y", TypeDomain(), body));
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
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
