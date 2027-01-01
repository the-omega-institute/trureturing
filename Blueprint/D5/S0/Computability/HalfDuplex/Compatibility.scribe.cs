using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class CompatibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/HalfDuplex/Compatibility.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which first views must agree in a three-round protocol?",
        H("Testing the last two rounds on reachable pairs"),
        Blocks(
            Paragraph(Text(
                "A first view consists of one private input and the corresponding first event. "
                + "Alice sends her input bit and Bob listens. Alice can record sending one. "
                + "Bob can record receiving zero. Both records occur, yet they cannot occur "
                + "together in this protocol. Testing every pair of individual records would "
                + "therefore impose an extra condition on the answers. The relation ReachableEdge "
                + "pairs two views when one first round produces both events. The label of the "
                + "edge is the value of the target function on the two original inputs.")),
            Node("realize-plan", "valid_iff_realizable", "When can one plan be realized?",
                Realization(),
                "A plan records an action, a last action depending on one bit, and an answer "
                + "depending on two bits. Validity requires that sending hides the incoming "
                + "bit from every later decision. For a fixed first event, read each later "
                + "bit from its recorded event. A receiver recovers the incoming bit. A sender "
                + "recovers the bit sent, and validity makes that substitution harmless. "
                + "This realizes even the answers off the reachable runs of a particular partner. "
                + "A common decoder across several plans can require extra agreement."),
            Node("extract-plans", "sound_actual", "Every reachable edge has the right answers",
                Fixed(Imp(Correct, And(Agreement, And(ValidAt("x", "X", "planA"),
                    ValidAt("y", "Y", "planB"))))),
                "Sound means that on every related pair, for all four remaining adversarial "
                + "bits, both continuations return the edge label. Choose a first-round witness "
                + "for the given edge and append the two adversarial bit pairs. Unfolding the "
                + "three events gives precisely the answers of the extracted plans. Each plan "
                + "also satisfies validity, even at a view with no incident edge."),
            Node("transpose", "sound_flip", "Exchange the two players",
                Transpose(),
                "Reverse the arguments of the relation and the target function, and exchange "
                + "the two plan families. Swapping the two adversarial bits in each remaining "
                + "round exchanges the two answer equations. This permits the same local "
                + "reasoning on columns as on rows."),
            Node("reachable-test", "correctAt_iff_sound_actual", "The edge test is sufficient",
                Fixed(Iff(Correct, Agreement)),
                "Given a run of the fixed protocol, its first bit pair witnesses an edge. "
                + "Apply agreement there to the actual next two bit pairs. The extracted plans "
                + "use the original history decoders, so their outputs are exactly those of "
                + "the run. The argument allows both players to send or both to listen. "
                + "It uses no assumptions about the size of the input or output types."))));

    private static DocumentBlock Node(string id, string name, string title, Formula statement,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula TypeDomain => F.Seq(F.Operatorname, F.Grp(F.Id("Type")));
    private static Formula Types(Formula law) =>
        All("X", TypeDomain, All("Y", TypeDomain, All("Z", TypeDomain, law)));
    private static Formula Plan => Call("Plan", Id("Z"));
    private static Formula Target => Arrow(Id("X"), Arrow(Id("Y"), Id("Z")));
    private static Formula Correct => Call("CorrectAt", Id("P"), Id("f"), Num(3));
    private static Formula Agreement => Call("Sound",
        Call("ReachableEdge", Id("P")), Call("label", Id("f")),
        Call("planA", Id("P")), Call("planB", Id("P")));

    private static Formula ValidAt(string v, string t, string plan) =>
        All(v, Call("FirstView", Id(t)), Call("Valid", Call(plan, Id("P"), Id(v))));

    private static Formula Fixed(Formula law) =>
        Types(All("P", Call("HalfDuplexProtocol", Id("X"), Id("Y"), Id("Z")),
            All("f", Target, law)));

    private static Formula Realization()
    {
        var history = Call("List", Id("HalfDuplexEvent"));
        var match = Equal(Call("actualLocalPlan", Id("act"), Id("out"), Id("e")), Id("a"));
        var exists = Some("act", Arrow(history, Id("HalfDuplexAction")),
            Some("out", Arrow(history, Id("Z")), match));
        return All("Z", TypeDomain, All("a", Plan,
            All("e", Id("HalfDuplexEvent"), Iff(Call("Valid", Id("a")), exists))));
    }

    private static Formula Transpose()
    {
        var relation = Arrow(Id("X"), Arrow(Id("Y"), Id("Prop")));
        var given = Call("Sound", Id("R"), Id("f"), Id("A"), Id("B"));
        var flipped = Call("Sound", Call("flip", Id("R")), Call("flip", Id("f")), Id("B"), Id("A"));
        return Types(All("R", relation, All("f", Target,
            All("A", Arrow(Id("X"), Plan), All("B", Arrow(Id("Y"), Plan), Imp(given, flipped))))));
    }
}
