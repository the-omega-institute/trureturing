using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.FixedPoints;

internal sealed class FairPruningStabilizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/FixedPoints/FairPruningStabilization";
    private const string Digest =
        "Fair pruning reaches the greatest common fixed subset with sharp call bounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Fair pruning on finite sets"),
        Blocks(
            Paragraph(Text("Quantum Geometry §24.1 treats one repeated deletion rule without "
                + "assuming monotonicity. The existing Lean theorem bounds both the time to "
                + "stabilization and the number of strict changes by the initial cardinality. "
                + "Here call n applies its indexed rule to the state after n calls. Different "
                + "labels may carry the same rule.")),
            Paragraph(Text("Write S(n) for the state after n calls from A₀, and C for the "
                + "union of common fixed subsets of A₀. Fairness means every label occurs "
                + "arbitrarily late. Bounded(B, σ) means that every half-open window of B call "
                + "indices contains every label.")),
            Describe.Lean(
                DescribeId.Create("fair-stabilizes-at-core"),
                DeclarationHandle.Create(Module + ".fair_stabilizes_at_core"),
                H("Fair pruning reaches the greatest common fixed subset"),
                StatementSource.FromAuthor(FairCoreStatement()),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/ConceptDynamics/apt1999essence")),
                Blocks(
                    Paragraph(Text("Monotonicity preserves each common fixed subset under every call "
                        + "and makes their union fixed by every rule. The descending states have a "
                        + "constant tail, and fairness makes that tail common fixed. C is nonempty "
                        + "exactly when the initial set contains a nonempty common fixed subset. "
                        + "Because the empty initial set gives the empty core, all initial sets "
                        + "have the same core exactly when there is no nonempty common fixed set. "
                        + "Apt's Section 2.1, Theorem 7 and Corollary 8, give the qualitative "
                        + "stabilization under reverse inclusion."))),
                DescribeRole.Theorem),
            Paragraph(Text("For m positive, let τ(m, B, d) be d if m is one and B times d "
                + "if m is at least two. In the upper bound, d counts the initial elements "
                + "outside C. In the witnesses the initial set is the full ambient set.")),
            Describe.Lean(
                DescribeId.Create("exact-stabilization-time"),
                DeclarationHandle.Create(Module + ".exact_stabilization_time"),
                H("Exact stabilization time under bounded gaps"),
                StatementSource.FromAuthor(ExactTimeStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The first bounded window must have a distinct call for every "
                        + "label. Conversely, a periodic word of length B containing every label "
                        + "meets each label in every sliding window.")),
                    Paragraph(Text("A bounded window beginning before arrival at C strictly decreases "
                        + "the state. Equal endpoints would make every intermediate state constant "
                        + "while all rules act. Count successive disjoint windows from time zero. "
                        + "Each such window before arrival removes at least one of the d elements. "
                        + "With one label, every single call is such a window. If d is zero, the "
                        + "initial state is already C.")),
                    Paragraph(Text("On the full set of d ordered elements, one rule keeps an element "
                        + "exactly when it belongs to the state and has a larger companion there. "
                        + "The other labels act by identity. The active rule deletes the largest "
                        + "element from each nonempty state. With multiple labels, place the active "
                        + "rule last in each period of length B. Its calls reach state times "
                        + "B, 2B and so on through B times d. With one label it acts on every call. "
                        + "Taking d equal to one and B greater than the prescribed time gives "
                        + "the fair delay witness."))),
                DescribeRole.Theorem))));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula X => F.Id("X");
    private static Formula R => F.Id("R");
    private static Formula U => F.Id("U");
    private static Formula A => F.Id("A");
    private static Formula C => F.Id("C");
    private static Formula Initial => Seq(A, Underscore, Grp(D(0)));
    private static Formula M => F.Id("m");
    private static Formula B => F.Id("B");
    private static Formula Deletions => F.Id("d");
    private static Formula Time => F.Id("n");
    private static Formula Labels => Call("Fin", M);

    private static Formula State(Formula at) => Call("S", at);
    private static Formula Calls(Formula count) => Seq(Tau, Open, M, Comma, B, Comma, count, Close);
    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);
    private static Formula Finite(Formula carrier) => Call("Finite", carrier);
    private static Formula Bounded() => Call("Bounded", B, Sigma);

    private static Formula Family(Formula carrier, Formula labels)
    {
        Formula subsets = Call("Set", carrier);
        return Seq(U, Colon, Sp, labels, Sp, To, Sp, subsets, Sp, To, Sp, subsets, Comma, Sp,
            Sigma, Colon, Sp, N, Sp, To, Sp, labels);
    }

    private static Formula RuleConditions(Formula carrier, Formula labels)
    {
        Formula r = F.Id("r");
        Formula rule = Seq(U, Underscore, Grp(r));
        return Seq(Open, Forall, Sp, r, InMacro, Sp, labels, Comma, Sp,
            Call("Monotone", rule), Sp, Land, Sp,
            Forall, Sp, A, Colon, Call("Set", carrier), Comma, Sp,
            rule, Open, A, Close, Sp, Subseteq, Sp, A, Close);
    }

    private static Formula FairCoreStatement()
    {
        Formula rule = Seq(U, Underscore, Grp(F.Id("r")));
        Formula fixedSubsets = Seq(OpenBrace, A, Sp, Mid, Sp, A, Sp, Subseteq, Sp, Initial,
            Sp, Land, Sp, Forall, Sp, F.Id("r"), InMacro, Sp, R, Comma, Sp,
            rule, Open, A, Close, Eq, A, CloseBrace);
        Formula start = F.Id("N");
        return Disp(Seq(
            Forall, Sp, X, Comma, R, Comma, Sp, Family(X, R), Comma, Sp,
            Initial, Colon, Call("Set", X), Comma, RowBreak,
            Finite(X), Sp, Land, Sp, RuleConditions(X, R), Sp, Land, Sp, Call("Fair", Sigma),
            Sp, Rightarrow, RowBreak,
            Call("IsGreatest", fixedSubsets, C), Sp, Land, Sp,
            Open, Exists, Sp, start, InMacro, Sp, N, Comma, Sp,
            Forall, Sp, Time, Sp, Geq, Sp, start, Comma, Sp, State(Time), Eq, C, Close));
    }

    private static Formula ExactTimeStatement()
    {
        Formula ordered = Call("Fin", Deletions);
        Formula one = Call("Fin", D(1));
        Formula prescribed = F.Id("T");
        return Disp(Seq(
            Forall, Sp, M, Comma, B, InMacro, Sp, N, Comma, Sp, D(0), Lt, M,
            Sp, Rightarrow, RowBreak,
            Grp(), Open, Open, Exists, Sp, Sigma, Colon, Sp, N, Sp, To, Sp, Labels, Comma, Sp,
            Bounded(), Close, Sp, Leftrightarrow, Sp, M, Sp, Leq, Sp, B, Close, RowBreak,
            Land, Sp, Open, Forall, Sp, X, Comma, Sp, Family(X, Labels), Comma, Sp,
            Initial, Colon, Call("Set", X), Comma,
            RowBreak, Grp(), Finite(X), Sp, Land, Sp, RuleConditions(X, Labels), Sp, Land, Sp,
            Bounded(), Sp, Rightarrow, RowBreak, Grp(), Forall, Sp, Time, Sp, Geq, Sp,
            Calls(Card(Seq(Initial, Sp, Setminus, Sp, C))), Comma, Sp, State(Time), Eq, C, Close,
            RowBreak, Land, Sp, Open, M, Sp, Leq, Sp, B, Sp, Rightarrow, Sp,
            Forall, Sp, Deletions, Sp, InMacro, Sp, N,
            Comma, Sp, Exists, Sp, Family(ordered, Labels), Comma,
            RowBreak, Grp(), RuleConditions(ordered, Labels), Sp, Land, Sp, Bounded(), Sp, Land, Sp,
            C, Eq, Emptyset, Sp, Land, Sp, Card(Seq(ordered, Sp, Setminus, Sp, C)),
            Eq, Deletions, Sp, Land,
            RowBreak, Grp(), Open, Forall, Sp, Time, InMacro, Sp, N, Comma, Sp,
            State(Time), Eq, C, Sp, Leftrightarrow, Sp, Calls(Deletions), Sp, Leq, Sp, Time,
            Close, Close, RowBreak, Land, Sp, Open, D(2), Sp, Leq, Sp, M, Sp, Rightarrow, Sp, Forall, Sp,
            prescribed, InMacro, Sp, N, Comma, Sp, Exists, Sp, Family(one, Labels), Comma, RowBreak,
            Grp(), RuleConditions(one, Labels), Sp, Land, Sp, Call("Fair", Sigma), Sp, Land, Sp,
            Card(Seq(one, Sp, Setminus, Sp, C)), Eq, D(1), Sp, Land, Sp,
            State(prescribed), Sp, Neq, Sp, C, Close));
    }
}
