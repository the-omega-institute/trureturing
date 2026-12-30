using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class SingleMarkerDepthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/SingleMarkerDepth.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With one marked phase, feedback and preset inputs have equal optimal costs for constant and needle patterns.",
        H("Constant and needle patterns with one marked phase"),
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
                "AdaptiveCost and FixedCost mean that such an experiment exists within budget N. "
                + "Write replicate(d,b) for d copies of b, and needle(a,b,n) for a followed by n "
                + "copies of b. The orbit(q,d) of a step of size d is q divided by gcd(d,q). "
                + "The function div rounds the quotient down.")),
            Paragraph(Text(
                "Follow the input choices made after blank observations, stopping at the budget "
                + "or the end of the path. Complete matches in this word must end in at least "
                + "q minus one residue classes. If two classes are missed, choose two history "
                + "lengths placing the marked times in those classes. For a nonempty pattern, fill "
                + "the histories with the opposite of its first bit to prevent crossing matches. "
                + "For the empty pattern every positive position is a hit. Both actual runs then "
                + "produce only blanks. The cost bound prevents any further query at the cutoff. "
                + "A continuation of length at least max(1,length(w)) ending in w at one missed "
                + "residue marks just one of these histories. This reasoning does not require an entire "
                + "hypothetical blank path to be realizable.")),
            Paragraph(Text(
                "Conversely, complete matches covering all but one residue distinguish different "
                + "phases. With the same phase, a difference due to a crossing match can be seen "
                + "by starting with the nonempty proper suffix of w ending at that match. In both families "
                + "one initial run of identical bits covers all these suffixes. An adaptive tree "
                + "can always play a preset word.")),
            Entry("constant", "constant_depth", "A constant pattern, including the empty word",
                Constant(),
                "The first possible complete hit is at the larger of one and d. The required "
                + "distinct residues need at least q minus one separate hits. Repeating b "
                + "through the resulting bound gives consecutive hits and starts with the tail."),
            Entry("needle", "needle_depth", "A different leading bit",
                Needle(),
                "Compare two equal-length histories, one consisting of b bits ending in a "
                + "single a and the other entirely of b bits. Choose their common length so "
                + "that the nth new bit is marked. Starting with n copies of b separates them. "
                + "If the truncated blank path misses this prefix, both histories see blanks "
                + "through the available first n queries. Every later test depends only on the "
                + "continuation and their common phase, so the adaptive tree cannot distinguish "
                + "them. This forces the prefix on the very path used for phase coverage. "
                + "The exact phase coverage theorem now supplies both the bound and a preset "
                + "word attaining it."))));

    private static Formula Costs(Formula word, Formula bound)
    {
        Formula Cost(string name) => Par(new Formula.Logic(
            Call(name, word, V("A"), V("blank"), V("N")), FormulaLogicOperator.Iff,
            Le(bound, V("N"))));
        return All("N", Nat(), Par(And(Cost("AdaptiveCost"), Cost("FixedCost"))));
    }

    private static Formula Constant()
    {
        var threshold = Seq(Call("max", D(1), V("d")), Sp, Plus, Sp, V("q"), Sp, Minus, Sp, D(2));
        var result = Costs(Call("replicate", V("d"), V("b")), threshold);
        return UnderMarker(All("d", Nat(), All("b", V("Bool"), result)));
    }

    private static Formula Needle()
    {
        var q = V("q");
        var n = V("n");
        var d = Seq(n, Sp, Plus, Sp, D(1));
        var extra = Call("div", Seq(q, Sp, Minus, Sp, D(2)), Call("orbit", q, d));
        var bound = Seq(q, Sp, Cdot, Sp, Par(d), Sp, Minus, Sp, D(1), Sp, Plus, Sp, extra);
        var cost = Costs(Call("needle", V("a"), V("b"), n), bound);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        var different = new Formula.Relation(V("a"), FormulaRelationOperator.NotEqual, V("b"));
        var conclusion = Implies(different, All("n", Nat(), Implies(positive, cost)));
        return UnderMarker(All("a", V("Bool"), All("b", V("Bool"), conclusion)));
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
