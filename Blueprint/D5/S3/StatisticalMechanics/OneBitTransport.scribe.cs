using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitTransportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitTransport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A backward bound on work gives a uniform guarantee for the forward tape fold.",
        H("How a work guarantee for one block extends to an entire tape"),
        Blocks(
            Paragraph(Text(
                "First consider a finite nonempty block set B with decidable equality. "
                + "Let L be a natural number, I(L) the indices from zero to L − 1, and s "
                + "a natural size at each index. A memory vector belongs to the product "
                + "of the sets I(s(r)). At index r a generator G(r) on blocks paired with "
                + "the active coordinate has nonnegative off-diagonal rates and zero row sums. "
                + "The rate from x to y multiplied by exp(−E(x)) equals the reverse rate "
                + "multiplied by exp(−E(y)), using the generator's energy E.")),
            Paragraph(Text(
                "For real times t, K(s,G,t,r) uses the matrix exponential of t(r) times "
                + "the local rate matrix on the block and coordinate r. Its entries vanish "
                + "when any other memory coordinate changes. Stochastic means that all "
                + "entries are nonnegative and each row sums to one.")),
            Describe.Lean(DescribeId.Create("kernel"),
                DeclarationHandle.Create(Prefix + "liftedKernel_stochastic"),
                H("A local transition preserves mass on the entire memory"),
                StatementSource.FromAuthor(KernelStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At a fixed incoming state, every possible local output has exactly "
                    + "one extension that leaves all inactive coordinates unchanged. "
                    + "The joint row therefore sums to the local row sum, and every entry "
                    + "is either zero or a nonnegative local probability."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Now let X be any finite state set, S any set of stages, and P and E real "
                + "transition weights and energies indexed by stages. For stage r define "
                + "T(r,V,x) as the sum over y of P(r,x,y) times (E(r,y) − E(r,x) + V(y)), "
                + "with the entire gain and continuation inside the product. For n stages "
                + "listed by f on I(n), take real values V(i,x) for every natural i. "
                + "Write Next(i) for i + 1, and Row(V,i) for the function x ↦ V(i,x). "
                + "Fold(f,V,n,x) applies these backward updates from the last stage to "
                + "the first, starting with Row(V,n), and evaluates the result at x.")),
            Describe.Lean(DescribeId.Create("continuation"),
                DeclarationHandle.Create(Prefix + "bellman_le_foldr_ofFn"),
                H("Local continuation bounds compose without normalized rows"),
                StatementSource.FromAuthor(BellmanStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For zero stages both sides equal the terminal value. Each update "
                    + "preserves pointwise order because every transition weight used by "
                    + "the stage is nonnegative. Apply this fact to the induction bound "
                    + "for the remaining stages and then use the first local inequality."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Let B be a finite set of blocks with decidable equality, R a finite set of "
                + "memory states and S any set of stages. Write X = B × R for the joint states. "
                + "Fix any finite ordered list rs of stages, possibly empty. Each stage r has "
                + "a real transition weight P(r,x,y) and a real energy E(r,x). Write M(r,x) "
                + "for the sum of P(r,x,y) over all y in X. Nonnegative weights with M(r,x) = 1 "
                + "give the probabilities of the possible destinations from x.")),
            Paragraph(Text(
                "A transition from x to y pays work E(r,y) − E(r,x). Given a continuation "
                + "value V, the backward update at x sums P(r,x,y) times "
                + "(E(r,y) − E(r,x) + V(y)) over y. Fix a real memory penalty p. Start with "
                + "V(b,v) = −p(v) and apply these updates from the last stage to the first. "
                + "Write F(b,v) for the resulting value.")),
            Paragraph(Text(
                "For any real memory weights a, write N(a) for their sum and Φ(a) for "
                + "the sum of a(v)p(v) over v in R. Fix initial weights u and arbitrary real "
                + "block functions L and g, representing a baseline and an additional gain. "
                + "Write C(b,v) = L(b) − p(v) + g(b).")),
            Paragraph(Text(
                "For every natural number J, including zero, let T(J) be the set of tapes "
                + "t indexed by 0 through J − 1 with entries in B. Write A(t) for the sum "
                + "of L(t(j)) over these positions plus the sum of g(t(j)). Starting with "
                + "memory weights u and zero work, load each block, run rs in order and "
                + "sum out the outgoing block while retaining the memory distribution. "
                + "Write W(t) for the accumulated expected work.")),
            Describe.Lean(DescribeId.Create("transport"), DeclarationHandle.Create(Prefix + "work_from_rows"),
                H("A lower bound for every finite tape"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Nonnegative transition probabilities with unit row sums preserve "
                        + "probability distributions. Loading a fixed block and summing out "
                        + "the outgoing block also preserve total probability.")),
                    Paragraph(Text(
                        "Suppose a block b changes the memory distribution from a to a′ "
                        + "and adds expected work w. Exchanging finite sums shows that the "
                        + "average of F(b,v) under a equals w − Φ(a′). Averaging the assumed "
                        + "row inequality therefore gives w ≥ L(b) + g(b) + Φ(a′) − Φ(a).")),
                    Paragraph(Text(
                        "Across consecutive blocks, each intermediate expected penalty "
                        + "cancels. The initial penalty has expectation zero and the final "
                        + "one has nonnegative expectation. Discarding the latter gives "
                        + "the claimed lower bound."))),
                DescribeRole.Theorem))));

    private static Formula KernelStatement()
    {
        var indices = App("I", F.Id("L"));
        var r = F.Id("r");
        var positiveSizes = All("r", indices, Le(D(1), App("s", r)));
        var nonnegativeTimes = All("r", indices, Le(D(0), App("t", r)));
        var lifted = App("K", F.Id("s"), F.Id("G"), F.Id("t"), r);
        var conclusion = All("r", indices, App("Stochastic", lifted));
        return Disp(Implies(Seq(Open, positiveSizes, Close),
            Implies(Seq(Open, nonnegativeTimes, Close), conclusion)));
    }

    private static Formula BellmanStatement()
    {
        var n = F.Id("n");
        var indices = App("I", n);
        var states = F.Id("X");
        var i = F.Id("i");
        var x = F.Id("x");
        var y = F.Id("y");
        var stage = App("f", i);
        var nonnegative = All("i", indices, All("x", states,
            All("y", states, Le(D(0), App("P", stage, x, y)))));
        var continuation = App("Row", F.Id("V"), App("Next", i));
        var local = All("i", indices, All("x", states,
            Le(App("V", i, x), App("T", stage, continuation, x))));
        var bound = All("x", states,
            Le(App("V", D(0), x), App("Fold", F.Id("f"), F.Id("V"), n, x)));
        return Disp(Implies(Seq(Open, nonnegative, Close),
            Implies(Seq(Open, local, Close), bound)));
    }

    private static Formula Statement()
    {
        var r = F.Id("r");
        var x = F.Id("x");
        var y = F.Id("y");
        var b = F.Id("b");
        var v = F.Id("v");
        var u = F.Id("u");
        var j = F.Id("J");
        var t = F.Id("t");

        var stages = F.Id("S");
        var states = F.Id("X");
        var blocks = F.Id("B");
        var memory = F.Id("R");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));

        var nonnegative = All("r", stages,
            All("x", states, All("y", states,
                Le(D(0), App("P", r, x, y)))));
        var stochastic = All("r", stages,
            All("x", states, Eq(App("M", r, x), D(1))));
        var initialNonnegative = All("v", memory,
            Le(D(0), App("u", v)));
        var initialMass = Eq(App("N", u), D(1));
        var penaltyNonnegative = All("v", memory,
            Le(D(0), App("p", v)));
        var initialPenalty = Eq(App("Φ", u), D(0));
        var rows = All("b", blocks, All("v", memory,
            Le(App("C", b, v), App("F", b, v))));

        var conclusion = All("J", naturals,
            All("t", App("T", j), Le(App("A", t), App("W", t))));

        var body = Implies(Seq(Open, nonnegative, Close),
            Implies(Seq(Open, stochastic, Close),
            Implies(Seq(Open, initialNonnegative, Close),
            Implies(initialMass,
            Implies(Seq(Open, penaltyNonnegative, Close),
            Implies(initialPenalty,
            Implies(Seq(Open, rows, Close), conclusion)))))));

        return Disp(body);
    }

    private static Formula App(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            domain, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
