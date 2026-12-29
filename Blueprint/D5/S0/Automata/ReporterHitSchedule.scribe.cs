using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ReporterHitScheduleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Automata/ReporterHitSchedule.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The orbit of a block length determines the shortest input covering all but one phase.",
        H("Covering clock phases with one repeated pattern"),
        Blocks(
            Paragraph(Text(
                "Word denotes finite binary words. The pattern needle(a,b,n) is a followed by "
                + "n copies of b. The letters are distinct. Prefix(u,x) means x starts with u, "
                + "and replicate(n,b) is the word of n copies of b. A hit at position j means "
                + "that j is positive, at most length(x), and the first j bits end in the pattern. "
                + "Covers(q,w,x) requires a hit of w in x at one of the two residues in each "
                + "pair of different residues modulo q. Equivalently, at most one residue is missed.")),
            Paragraph(Text(
                "All arithmetic uses natural numbers. Write d for n plus one, g for gcd(d,q), "
                + "and r for orbit(q,d), which equals q divided by g. The function div is "
                + "integer division rounded down. The prefix requirement models the bits needed "
                + "to detect a match crossing the boundary of an unknown past.")),
            Entry("cover", "needle_cover_iff", "Exact budget for covering the phases",
                Bound(),
                "Choose q minus one hits in distinct classes and sort their endpoints. "
                + "The first endpoint is at least 2d − 1 because a cannot occur in the required "
                + "prefix. A later copy cannot start inside an earlier one, so every gap is at "
                + "least d. Each group of r consecutive gaps sums to at least rd + 1, since "
                + "rd is divisible by q and the endpoints have different residues. Grouping the "
                + "q − 2 gaps gives the asserted lower bound. For equality, start with the prefix "
                + "and append q − 1 copies of the pattern, inserting one extra bit before each "
                + "copy whose zero-based index is a positive multiple of r. Endpoint i is "
                + "2d − 1 + id + div(i,r). Equal residues would give equal quotients div(i,r) "
                + "modulo g, hence equal quotients since both are below g. Cancelling d modulo "
                + "q then forces the indices to agree modulo r. They lie in the same block "
                + "of r indices and must coincide. The last endpoint gives the claimed length."))));

    private static Formula Bound()
    {
        var q = V("q");
        var n = V("n");
        var x = V("x");
        var a = V("a");
        var b = V("b");
        var budget = V("N");
        var d = Seq(n, Sp, Plus, Sp, D(1));
        var head = Call("Prefix", Call("replicate", n, b), x);
        var size = Le(Call("length", x), budget);
        var hits = Call("Covers", q, Call("needle", a, b, n), x);
        var word = Exists("x", V("Word"), Par(And(head, Par(And(size, hits)))));
        var extra = Call("div", Seq(q, Sp, Minus, Sp, D(2)), Call("orbit", q, d));
        var threshold = Seq(q, Sp, Cdot, Sp, Par(d), Sp, Minus, Sp, D(1), Sp, Plus, Sp, extra);
        var iff = new Formula.Logic(Par(word), FormulaLogicOperator.Iff, Le(threshold, budget));
        var diff = new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        var result = Implies(Le(D(2), q), Implies(positive, Implies(diff, All("N", Nat(), Par(iff)))));
        result = All("a", V("Bool"), All("b", V("Bool"), result));
        return Disp(All("q", Nat(), All("n", Nat(), result)));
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
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll,
            FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create(name), domain, body);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
