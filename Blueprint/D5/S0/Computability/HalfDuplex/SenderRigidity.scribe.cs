using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class SenderRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/HalfDuplex/SenderRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What can a sender learn in the last round?",
        H("Two different answers force a reply"),
        Blocks(
            Paragraph(Text(
                "Fix two rounds of a half-duplex protocol. A row is an Alice view and a column "
                + "is a Bob view. The relation R specifies which pairs can occur together. "
                + "The value of f labels each related pair. Suppose Alice sends bit t on row x "
                + "and two columns on that row have different labels. She must distinguish "
                + "them by the end of the last round. How much does this tell us about Bob?")),
            Paragraph(Text(
                "A plan specifies an action, a last action given the first incoming bit, "
                + "and an answer given both incoming bits. The wire carries a sent bit and "
                + "otherwise supplies the indicated noise bit. Edge requires both answers "
                + "to equal the label for all four noise bits. V records the send and the "
                + "variation on the row. Matches permits a row to send t or to listen.")),
            Node("forced-reply", "sender_rigidity_exact_of_local_conditions",
                "One observation at a shared column suffices", Law(),
                "Require Edge on the chosen row. Alice's last action is constant there. "
                + "For the first incoming bits sampled with false noise, her answer function "
                + "agrees with its value at false. If her last action at false sends, her "
                + "answer at false ignores the final bit. Sending again would then make all "
                + "labels equal. She must listen. Her two answers at first bit false therefore "
                + "give the entire row range, and variation makes both distinct and attained. "
                + "Each neighbor must send the unique bit selecting its label. Listening would "
                + "let noise select either answer. Bob's own answer after t is the row label "
                + "for both final noise values. At a matching row sharing that column, the "
                + "second premise checks only Bob's answer at one noise tuple. He sees t "
                + "there too, so the labels agree. SenderRigidity collects these conclusions."))));

    private static DocumentBlock Node(string id, string name, string title, Formula statement,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula TypeDomain => F.Seq(F.Operatorname, F.Grp(F.Id("Type")));

    private static Formula Law()
    {
        var x = Id("x");
        var y = Id("y");
        var u = Id("u");
        var t = Id("t");
        var bits = Id("Bool");
        var zero = Id("false");
        var alice = Call("A", x);
        var other = Call("A", u);
        var bob = Call("B", y);
        var paired = Call("R", x, y);
        var first = Call("wire", Call("action", bob), zero);
        var received = Call("wire", Call("action", other), t);
        var last = Call("wire", Call("last", other, first), zero);
        var row = All("y", Id("Y"), Imp(paired, Call("Edge", alice, bob, Call("f", x, y))));
        var sample = Equal(Call("answer", bob, received, last), Call("f", u, y));
        var match = Call("Matches", Call("action", other), t);
        var shared = All("u", Id("X"), All("y", Id("Y"),
            Imp(match, Imp(paired, Imp(Call("R", u, y), sample)))));
        var fixedLast = All("i", bits, Equal(Call("last", alice, Id("i")), Call("last", alice, zero)));
        var fixedFirst = All("y", Id("Y"), Imp(paired,
            Equal(Call("answer", alice, first), Call("answer", alice, zero))));
        var send = Equal(Call("last", alice, zero), Call("send", Id("b")));
        var fixedAnswer = All("b", bits, Imp(send, All("d", bits,
            Equal(Call("answer", alice, zero, Id("d")), Call("answer", alice, zero, zero)))));
        var varies = Call("V", Id("R"), Id("f"), Id("A"), x, t);
        var result = Call("SenderRigidity", Id("R"), Id("f"), Id("A"), Id("B"), x, t);
        var implication = Imp(row, Imp(shared, Imp(fixedLast,
            Imp(fixedFirst, Imp(fixedAnswer, Imp(varies, result))))));
        var plan = Call("Plan", Id("Z"));
        var fixedRow = All("x", Id("X"), All("t", bits, implication));
        var plans = All("A", Arrow(Id("X"), plan), All("B", Arrow(Id("Y"), plan), fixedRow));
        var relation = Arrow(Id("X"), Arrow(Id("Y"), Id("Prop")));
        var target = Arrow(Id("X"), Arrow(Id("Y"), Id("Z")));
        var problem = All("R", relation, All("f", target, plans));
        return All("X", TypeDomain, All("Y", TypeDomain, All("Z", TypeDomain, problem)));
    }
}
