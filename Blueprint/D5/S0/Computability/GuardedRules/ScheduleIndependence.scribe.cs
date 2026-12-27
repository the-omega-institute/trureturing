using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class ScheduleIndependenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/ScheduleIndependence.";

    private static readonly Formula
        I = F.Id("I"), J = F.Id("J"), c = F.Id("c"), j = F.Id("j"),
        r = F.Id("r"), s = F.Id("s"), t = F.Id("t"), w = F.Id("w"),
        x = F.Id("x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Guarded rules can agree under every schedule without commuting, and programs of commuting rules compute strictly fewer functions.",
        H("Agreement of Schedules Without Commutation"),
        Blocks(
            Paragraph(Text("For reduced guarded rules with nonzero guards, commuting pairwise forces every schedule "
                + "to halt in the same state after the same firings. The converse fails. The two theorems "
                + "below give small families of rules that do not commute, although all schedules agree in "
                + "one respect or another, and show that dropping commutation enlarges the class of "
                + "computed functions.")),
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
            Theorem("agreement-without-commutation", "agreement_without_commuting", "Schedules can agree although the rules do not commute",
                Rows(
                    Seq(Open, Exists, Sp, r, Colon, Sp, Fn("Fin", D(2)), Sp, To, Sp, Rule(Three), Comma, SemiSpace,
                        Shape(D(2)), Sp, Land),
                    Indent(Open, Forall, Sp, s, Sp, InMacro, Sp, States(Three), Comma, SemiSpace, Halting(D(2)), Sp, Land, Sp,
                        Exists, Sp, Typed(States(Three), t), SemiSpace, Typed(Seq(Fn("Fin", D(2)), Sp, To, Sp, N), c), Comma),
                    Indent(Indent(All(w, Words(D(2)), Seq(Maximal, Sp, Rightarrow, Sp, Fn("run", r, w, s), Eq, t, Sp, Land, Sp,
                        All(j, Fn("Fin", D(2)), Seq(Count(j, w), Eq, At(c, j))))), Close)),
                    Indent(Land, Sp, Not(Paren(AllCommute(Fn("Fin", D(2))))), Close),
                    Seq(Land, Sp, Open, Exists, Sp, r, Colon, Sp, Fn("Fin", D(4)), Sp, To, Sp, Rule(Three), Comma, SemiSpace,
                        Shape(D(4)), Sp, Land),
                    Indent(Open, Forall, Sp, s, Sp, InMacro, Sp, States(Three), Comma, SemiSpace, Halting(D(4)), Sp, Land),
                    Indent(Indent(All(w, Words(D(4)), Seq(Maximal, Sp, Rightarrow, Sp, new Formula.Absolute(w), Eq,
                        Over(Sum, Seq(j, Sp, InMacro, Sp, Fn("Fin", D(4))), Fn("firingCount", Sub(r, j), s)))), Close)),
                    Indent(Land, Sp, Not(Paren(AllCommute(Fn("Fin", D(4))))), Close)), AssessedProvenance.FromRepo(),
                "Call the three registers A, B and C. The first family consists of the rules A to B and B "
                + "to C, each moving one unit. Whatever the order, everything ends in C: the first rule "
                + "fires s(A) times and the second fires s(A) + s(B) times. The rules do not commute, "
                + "because the first can enable the second.",
                "The second family has the rules A to B, A to C, and two rules that remove one unit from "
                + "B and from C. A unit in A takes part in two firings and a unit in B or C in one, so "
                + "every maximal sequence has length 2 s(A) + s(B) + s(C). This is also the sum of the four "
                + "firing counts, the value that holds for commuting rules. The first two rules compete for "
                + "A, so they do not commute.",
                "Consequently neither a common final state with common letter counts nor the expected "
                + "length characterises commutation. The final state has to agree with the closed formula "
                + "itself."),
            Theorem("commuting-programs-are-weaker", "commuting_class_strict", "Commuting programs compute fewer functions",
                Rows(
                    Seq(Open, Exists, Sp, Typed(Fn("Program", D(1)), Parts), Comma, SemiSpace,
                        Paren(All(j, J, Fn("Reduced", Sub(r, j)))), Sp, Land, Sp,
                        Paren(All(j, J, Seq(Den(Sub(r, j)), Neq, Sp, D(0))))),
                    Indent(Land, Sp, Fn("Injective", r), Sp, Land, Sp, Computed, Close),
                    Seq(Land, Sp, Not(Paren(Some(P, Fn("Program", D(1)), Seq(Fn("Commuting", P), Sp, Land, Sp, Computed)))))), AssessedProvenance.FromRepo(),
                "A program P consists of registers I, names J of rules r_j, an input register, constants "
                + "e and an output register, and computing a function means that every schedule halts with "
                + "its value in the output register. The function x + floor(x/2) is computed under every "
                + "schedule by three rules on registers X, Y, Z and O: one unit of X becomes one unit of Y "
                + "and one of Z, a unit of Y becomes a unit of O, and two units of Z become a unit of O.",
                "A commuting program cannot do this. There the input register belongs to the guard of at "
                + "most one rule, so the only input can occur in one quotient or as a free summand, but not "
                + "in both. A constant plus b min(C, floor(x/m)) and an input plus a constant both differ "
                + "from x + floor(x/2) at some x at most two, and the two kinds of remainder do not exceed "
                + "x or are bounded.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/FiringSequences")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/ReducedSchedules")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/ComputedFunctions")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula P => F.Id("P");

    private static Formula Components =>
        Seq(Open, I, Comma, Sp, J, Comma, Sp, r, Comma, Sp, Op("in"), Comma, Sp, F.Id("e"), Comma, Sp, Op("out"), Close);

    private static Formula Parts => Seq(P, Eq, Components);

    private static Formula Computed => Fn("Computes", P, Paren(Seq(x, Sp, Mapsto, Sp, x, Plus, Floor(x, D(2)))));

    private static Formula Three => Fn("Fin", D(3));

    private static Formula Words(Formula size) => Fn("List", Fn("Fin", size));

    private static Formula Maximal => Fn("IsMaximalWord", r, s, w);

    private static Formula Shape(Formula size) => Join(Land,
        Paren(All(j, Fn("Fin", size), Fn("Reduced", Sub(r, j)))),
        Paren(All(j, Fn("Fin", size), Seq(Den(Sub(r, j)), Neq, Sp, D(0)))));

    private static Formula Halting(Formula size) => Not(Paren(Some(SigmaLower,
        Paren(Seq(N, Sp, To, Sp, Fn("Fin", size))), Fn("IsInfiniteFiring", r, s, SigmaLower))));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula States(Formula registers) => Seq(N, Caret, Grp(Open, registers, Close));

    private static Formula Rule(Formula registers) => Fn("Rule", registers);

    private static Formula Den(Formula rule) => Sub(F.Id("d"), rule);

    private static Formula Map(Formula rule) => Sub(F.Id("T"), rule);

    private static Formula Count(Formula letter, Formula word) =>
        Sub(Seq(Lvert, Sp, word, Sp, Rvert), letter);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula Join(Formula connective, params Formula[] parts) =>
        parts.Aggregate((left, right) => Seq(left, Sp, connective, Sp, right));

    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Some(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula Over(Formula op, Formula range, Formula body) =>
        Seq(op, Underscore, Grp(range), Sp, body);

    private static Formula Floor(Formula top, Formula bottom) =>
        Seq(Lfloor, Sp, new Formula.Fraction(top, bottom), Sp, Rfloor);

    private static Formula Commutes(Formula left, Formula right) =>
        Seq(Map(left), Sp, Circ, Sp, Map(right), Eq, Map(right), Sp, Circ, Sp, Map(left));

    private static Formula AllCommute(Formula names) => Seq(
        Forall, Sp, F.Id("j"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, names, Comma, SemiSpace,
        F.Id("j"), Neq, Sp, F.Id("t"), Sp, Rightarrow, Sp,
        Commutes(Sub(F.Id("r"), F.Id("j")), Sub(F.Id("r"), F.Id("t"))));
}
