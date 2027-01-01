using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class FirstActionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/HalfDuplex/FirstActions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which first moves could give a three-round advantage?",
        H("First moves in adversarial communication"),
        Blocks(
            Paragraph(Text(
                "Alice holds x and Bob holds y. Each player can send zero, send one or listen. "
                + "A sender records its own bit. When both listen, an adversary chooses their "
                + "received bits independently. CorrectAt means that both output rules recover "
                + "the same value f(x,y) from their respective event histories on every run. "
                + "HalfDuplexComputes asks for such a protocol at exactly n rounds. "
                + "ClassicalComputes asks for a binary protocol tree of depth at most n. "
                + "The types are unrestricted. An empty output type precludes both kinds of "
                + "protocol, since the empty history must have an output and a finite tree has "
                + "a leaf. With an inhabited output type and an empty input product a constant "
                + "answer works at every budget.")),
            Node("classical-split", "classical_split", "A bit selects one of two restrictions",
                Split(),
                "For bit b, restrict(f,p,b) takes a pair consisting of an Alice input x "
                + "satisfying p(b,x) and any Bob input y to f(x,y). The two sets may "
                + "overlap. Alice sends r(x) and follows the corresponding tree. Extend each "
                + "of its Alice queries by a default bit outside that set. The cover condition "
                + "guarantees that the extension preserves all answers on the selected branch. "
                + "The root adds one to the common depth bound."),
            Node("transpose-tree", "classicalComputes_flip", "Transposing a classical tree",
                FunctionLaw(Imp(Classical(Id("f")), Classical(Call("transpose", Id("f"))))),
                "Transpose exchanges the two arguments. Swap the speakers at every internal "
                + "node and keep each leaf. Induction on the tree preserves depth and exchanges "
                + "the two arguments of its evaluation."),
            Node("recover-action", "eventAction_round", "A local event reveals the chosen action",
                Actions(),
                "The eventAction map reads a sent bit from a sending event and returns listen "
                + "on either receiving event. Applying it to the two components of one round "
                + "recovers both chosen actions, even if the adversary supplies the bits."),
            Node("transpose-run", "flip", "Transposing a correct protocol",
                WithProtocol(Imp(Call("CorrectAt", Id("P"), Id("f"), Id("n")),
                    Call("CorrectAt", Call("flip", Id("P")), Call("transpose", Id("f")), Id("n")))),
                "Exchange the players and reverse the two components of every adversary choice. "
                + "Induction on time exchanges the two histories, so each new output rule "
                + "inherits the other player’s guarantee."),
            Node("next-views", "run_next_views", "Extending a pair of realized histories",
                NextViews(),
                "Write run for the ordered pair of histories, and snoc for appending one event. "
                + "The action maps aliceAct and bobAct use their own history and input. "
                + "The wire carries a sent bit, with the specified adversary component as "
                + "fallback when the other player listens. The localEvent map keeps the "
                + "sender’s bit and gives the wire value to a listener."),
            Node("two-rounds", "feasible_through_two", "Feasibility agrees through two rounds",
                FunctionLaw(Imp(AtMost(2), Iff(Call("HalfDuplexComputes", Id("f"), Id("n")),
                    Classical(Id("f"))))),
                "At zero rounds give the leaf the value of Alice’s output on the empty "
                + "history. At one round the local decisions "
                + "force an answer computable with one bit. At two rounds, if both players "
                + "can start by listening, the silence classification gives at most three "
                + "answers depending on one coordinate. Otherwise one player always starts "
                + "by sending. Split on that bit and solve each restricted problem in one "
                + "round. A classical tree in turn admits a simulation with one sender per round."),
            Node("global-decoders", "global_of_local", "Removing private inputs from output rules",
                Decoders(),
                "Suppose decoders A and B can also read their respective private inputs. For "
                + "each reachable history choose a compatible input. Splicing two executions "
                + "at the shared history preserves the other player’s observations and forces "
                + "agreement of the decoded answers. The chosen input therefore works on every "
                + "run reaching that history. For unused histories take the original output "
                + "on the empty history. The action maps are unchanged."),
            Node("reduced-start", "classical_iff_reduced_start",
                "A three-round advantage would require every first action on both sides",
                FunctionLaw(Imp(AtMost(3), Iff(Classical(Id("f")),
                    Call("ReducedStart", Id("f"), Id("n"))))),
                "ReducedStart asks for a correct protocol. At n equal to three it additionally "
                + "requires at least one player to omit some action across all first inputs. "
                + "Up to two rounds there is no restriction and the previous equivalence applies. "
                + "At three rounds a simulation with one sender suffices, since two listening inputs "
                + "would give a silent pair. In reverse, a player who never listens can send "
                + "the first bit classically. If a bit is missing, a listener facing that player "
                + "can use the complement of the omitted bit. In a silent round choose the "
                + "corresponding adversary component to equal that complement. One "
                + "classical bit and the local inputs then supply compatible first events. "
                + "Remove the private inputs from the remaining decoders and apply the two-round "
                + "equivalence on each branch. This condition concerns the existence of a "
                + "suitable protocol. Other protocols for the same function may use every action."))));

    private static DocumentBlock Node(string id, string name, string title, Formula statement,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula AtMost(int k) =>
        new Formula.Relation(Id("n"), FormulaRelationOperator.LessThanOrEqual, Num(k));
    private static Formula Nat => F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static Formula Bits => Call("Prod", Id("Bool"), Id("Bool"));
    private static Formula Events => Call("List", Id("HalfDuplexEvent"));
    private static Formula Protocol => Call("HalfDuplexProtocol", Id("X"), Id("Y"), Id("Z"));
    private static Formula Classical(Formula f) => Call("ClassicalComputes", f, Id("n"));
    private static Formula Types(Formula law)
    {
        var t = F.Seq(F.Operatorname, F.Grp(F.Id("Type")));
        return All("X", t, All("Y", t, All("Z", t, law)));
    }

    private static Formula FunctionLaw(Formula law) =>
        Types(All("f", Arrow(Id("X"), Arrow(Id("Y"), Id("Z"))), All("n", Nat, law)));

    private static Formula WithProtocol(Formula law) => FunctionLaw(All("P", Protocol, law));

    private static Formula Split()
    {
        var cover = All("x", Id("X"), Call("p", Call("r", Id("x")), Id("x")));
        var pieces = All("b", Id("Bool"), Classical(Call("restrict", Id("f"), Id("p"), Id("b"))));
        var bound = Call("ClassicalComputes", Id("f"), Add(Id("n"), Num(1)));
        return FunctionLaw(All("r", Arrow(Id("X"), Id("Bool")),
            All("p", Arrow(Id("Bool"), Arrow(Id("X"), Id("Prop"))), Imp(cover, Imp(pieces, bound)))));
    }

    private static Formula Actions()
    {
        var round = Call("halfDuplexRound", Id("a"), Id("b"), Id("u"));
        var law = And(Equal(Call("eventAction", Call("fst", round)), Id("a")),
            Equal(Call("eventAction", Call("snd", round)), Id("b")));
        return All("a", Id("HalfDuplexAction"), All("b", Id("HalfDuplexAction"), All("u", Bits, law)));
    }

    private static Formula Run(Formula time) =>
        Call("run", Id("P"), Id("x"), Id("y"), Id("u"), time);

    private static Formula Inputs(Formula law) =>
        All("x", Id("X"), All("y", Id("Y"), All("u", Arrow(Nat, Bits), law)));

    private static Formula NextViews()
    {
        var a = Call("aliceAct", Id("P"), Id("A"), Id("x"));
        var b = Call("bobAct", Id("P"), Id("B"), Id("y"));
        var u = Call("u", Id("n"));
        var left = Call("snoc", Id("A"), Call("localEvent", a, Call("wire", b, Call("fst", u))));
        var right = Call("snoc", Id("B"), Call("localEvent", b, Call("wire", a, Call("snd", u))));
        var before = Equal(Run(Id("n")), Call("pair", Id("A"), Id("B")));
        var after = Equal(Run(Add(Id("n"), Num(1))), Call("pair", left, right));
        return Types(All("P", Protocol, Inputs(All("n", Nat,
            All("A", Events, All("B", Events, Imp(before, after)))))));
    }

    private static Formula Decoders()
    {
        var target = Call("f", Id("x"), Id("y"));
        var run = Run(Id("n"));
        var outputs = And(Equal(Call("A", Id("x"), Call("fst", run)), target),
            Equal(Call("B", Id("y"), Call("snd", run)), target));
        var law = Imp(Inputs(outputs), Call("HalfDuplexComputes", Id("f"), Id("n")));
        return WithProtocol(All("A", Arrow(Id("X"), Arrow(Events, Id("Z"))),
            All("B", Arrow(Id("Y"), Arrow(Events, Id("Z"))), law)));
    }
}
