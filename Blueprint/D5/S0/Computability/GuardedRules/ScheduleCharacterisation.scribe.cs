using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class ScheduleCharacterisationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/ScheduleCharacterisation.";

    private static readonly Formula
        I = F.Id("I"), J = F.Id("J"), i = F.Id("i"), j = F.Id("j"),
        r = F.Id("r"), s = F.Id("s"), t = F.Id("t"), w = F.Id("w");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For reduced guarded rules, the closed formula for the final state is right from every initial state only when the rules commute pairwise.",
        H("A Characterisation of Commuting Families"),
        Blocks(
            Paragraph(Text("A family of guarded rules that commute pairwise has a closed formula for its final "
                + "state: add the displacement of each rule j exactly k_j times, where k_j is the smallest "
                + "quotient of s(i) by d_j(i), rounded down, over the registers i of its guard. The first "
                + "theorem below shows that the formula is not merely a consequence of commutation. If it "
                + "is right for every initial state, the rules commute. The second theorem starts from the "
                + "numbers k_j instead and does not assume that the rules are reduced.")),
            Paragraph(Text("A state is a vector of natural numbers with one entry for each register in I and "
                + "finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors "
                + "d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is "
                + "an integer vector, and T_r is the map on states that fires r when it may fire and "
                + "changes nothing otherwise. The rule is reduced when no register occurs in both a_r and "
                + "d_r.")),
            Paragraph(Text("A word is a finite list of rule names, |w|_j counts the letter j in the word w, and "
                + "run(r, w, s) is the state after applying the maps of its letters to s in order. The word "
                + "is a maximal firing sequence from s when each letter is enabled at its turn and no rule "
                + "is enabled at the end, and an infinite sequence of names is an infinite firing when all "
                + "its finite beginnings can be fired. The number firingCount(r, s) is the smallest "
                + "quotient of s(i) by d_r(i), rounded down, over the registers i of the guard.")),
            Theorem("commuting-families-characterised", "commuting_tfae", "Five equivalent descriptions of commuting families",
                Rows(
                    Seq(Given(Typed(Type, I, J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r), Instance("DecidableEq", J))),
                    Indent(Paren(All(j, J, Fn("Reduced", Sub(r, j)))), Sp, Rightarrow),
                    Seq(Say("the", "following", "are", "equivalent"), Colon),
                    Item(D(1), Guards, Sp, Land, Sp, Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace, j, Neq, Sp, t, Sp,
                        Rightarrow, Sp, Apart(Den(Sub(r, j)), Den(Sub(r, t))))), Sp, Land),
                    Indent(Indent(Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, J, Comma, SemiSpace,
                        Apart(Den(Sub(r, j)), Num(Sub(r, t))))))),
                    Item(D(2), Guards, Sp, Land, Sp, Fn("Injective", r), Sp, Land, Sp, Paren(AllCommute(J))),
                    Item(D(3), Forall, Sp, Typed(States(I), s), Comma, SemiSpace, Halting, Sp, Land),
                    Indent(Indent(Forall, Sp, Typed(Words, w), Comma, SemiSpace, Maximal, Sp, Leftrightarrow, Sp,
                        All(j, J, Seq(Count(j, w), Eq, Firings(j))))),
                    Item(D(4), Forall, Sp, Typed(States(I), s), Comma, SemiSpace, FinitelyMany, Sp, Land, Sp, Halting, Sp, Land),
                    Indent(Indent(Forall, Sp, Typed(Words, w), Comma, SemiSpace, Maximal, Sp, Rightarrow, Sp,
                        All(i, I, Seq(InZ(At(Fn("run", r, w, s), i)), Eq, FinalStateAt(i))))),
                    Item(D(5), Forall, Sp, Typed(States(I), s), Comma, SemiSpace, FinitelyMany, Sp, Land, Sp,
                        Paren(All(i, I, Seq(D(0), Leq, Sp, FinalStateAt(i)))), Sp, Land),
                    Indent(Indent(Forall, Sp, j, Sp, InMacro, Sp, J, Comma, SemiSpace,
                        Not(Paren(All(i, I, Seq(InZ(At(Den(Sub(r, j)), i)), Leq, Sp, FinalStateAt(i)))))))), AssessedProvenance.FromRepo(),
                "All rules are assumed reduced. The family may be infinite and may list a rule more than "
                + "once. The first condition speaks only about supports, the second about maps. The third "
                + "says that every schedule halts after firing each rule j exactly k_j times. The fourth "
                + "says that every schedule halts in the state given by the formula, and the fifth that the "
                + "formula always gives a state in which nothing can fire.",
                "The step from the fifth condition to the first is the substantial one. A rule with zero "
                + "guard is enabled at every nonnegative vector, so all guards are nonzero. Suppose that two "
                + "guards share a register, and choose such a pair with the smallest union of guards. For a "
                + "suitable state with just enough supply for the pair, the formula charges the shared "
                + "supply once for each rule and becomes negative, or it leaves a rule enabled. Hence the "
                + "guards are disjoint. If now the numerator of a rule j meets the guard of a rule t at a "
                + "register i, start with many copies of the guard of j and enough supply for t everywhere "
                + "except at i. Only j has a positive firing count, and its firings refill i, so the "
                + "formula gives a state in which t is enabled.",
                "The fourth and fifth conditions ask that only finitely many k_j are nonzero, so that the "
                + "formula is a finite sum. This is automatic for a finite family.",
                "The rules have to be reduced. Let one rule require a unit of A and return it, and let a "
                + "second rule remove a unit of A. They are different and commute, because the first changes "
                + "no state. Both firing counts equal s(A), so F(s) = 0 at A, where neither rule is enabled. "
                + "Hence the second and fifth conditions hold. The guards share A, so the first condition "
                + "fails, and the first rule can fire for ever, so the third and fourth fail. This example "
                + "was checked by hand and is not compiled in Lean. It is not decided here whether the "
                + "fourth condition alone forces the rules to be reduced."),
            Theorem("firing-counts-force-commutation", "letter_counts_iff", "The firing counts are right only for commuting reduced rules",
                Rows(
                    Seq(Given(Typed(Type, I, J), Instance("DecidableEq", J), Typed(Seq(J, Sp, To, Sp, Rule(I)), r))),
                    Indent(Open, Forall, Sp, Typed(States(I), s), Comma, SemiSpace, Halting, Sp, Land),
                    Indent(Indent(Forall, Sp, Typed(Words, w), Comma, SemiSpace, Maximal, Sp, Leftrightarrow, Sp,
                        All(j, J, Seq(Count(j, w), Eq, Firings(j))), Close)),
                    Indent(Leftrightarrow, Sp, Paren(All(j, J, Fn("Reduced", Sub(r, j)))), Sp, Land, Sp, Guards,
                        Sp, Land, Sp, Fn("Injective", r)),
                    Indent(Indent(Land, Sp, Paren(AllCommute(J))))), AssessedProvenance.FromRepo(),
                "This is the equivalence of the third and second conditions for a family of arbitrary "
                + "guarded rules, with the assumption that they are reduced turned into a conclusion.",
                "Suppose that the maximal firing sequences are the words given by the firing counts. No "
                + "guard is zero, since a rule with zero guard is enabled for ever and every schedule halts. "
                + "To see that rule j is reduced, start from the state d_j + max(d_j - a_j, 0). There j can "
                + "fire twice in a row, and some maximal firing sequence begins with these two firings. So "
                + "the firing count of j is at least two, which means that 2 d_j is at most "
                + "d_j + max(d_j - a_j, 0) at every register. Hence a_j vanishes wherever d_j does not.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/FiringSequences")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/ReducedSchedules")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula FinalStateAt(Formula register) => At(Fn("finalState", r, s), register);

    private static Formula Guards => Paren(All(j, J, Seq(Den(Sub(r, j)), Neq, Sp, D(0))));

    private static Formula Firings(Formula letter) => Fn("firingCount", Sub(r, letter), s);

    private static Formula Words => Fn("List", J);

    private static Formula Maximal => Fn("IsMaximalWord", r, s, w);

    private static Formula Halting => Not(Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)), Fn("IsInfiniteFiring", r, s, SigmaLower))));

    private static Formula FinitelyMany =>
        Finite(SetOf(j, Seq(Firings(j), Neq, Sp, D(0))));

    private static Formula Item(Formula number, params Formula[] parts) =>
        Seq(Open, number, Close, Quad, Sp, Seq(parts));

    private static Formula Apart(Formula left, Formula right) => All(i, I, Not(Paren(Seq(
        At(left, i), Neq, Sp, D(0), Sp, Land, Sp, At(right, i), Neq, Sp, D(0)))));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Type => Op("Type");

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula States(Formula registers) => Seq(N, Caret, Grp(Open, registers, Close));

    private static Formula Rule(Formula registers) => Fn("Rule", registers);

    private static Formula Num(Formula rule) => Sub(F.Id("a"), rule);

    private static Formula Den(Formula rule) => Sub(F.Id("d"), rule);

    private static Formula Map(Formula rule) => Sub(F.Id("T"), rule);

    private static Formula Count(Formula letter, Formula word) =>
        Sub(Seq(Lvert, Sp, word, Sp, Rvert), letter);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Some(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Given(params Formula[] binders) => Seq(Forall, Sp, Seq(binders), Comma);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Fn(name, type), CloseBracket);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));

    private static Formula SetOf(Formula variable, Formula condition) =>
        Seq(OpenBrace, variable, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) })]));

    private static Formula Finite(Formula set) => Seq(set, Say("is", "finite"));

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula InZ(Formula value) => Seq(Open, value, Colon, Sp, Z, Close);

    private static Formula Commutes(Formula left, Formula right) =>
        Seq(Map(left), Sp, Circ, Sp, Map(right), Eq, Map(right), Sp, Circ, Sp, Map(left));

    private static Formula AllCommute(Formula names) => Seq(
        Forall, Sp, F.Id("j"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, names, Comma, SemiSpace,
        F.Id("j"), Neq, Sp, F.Id("t"), Sp, Rightarrow, Sp,
        Commutes(Sub(F.Id("r"), F.Id("j")), Sub(F.Id("r"), F.Id("t"))));
}
