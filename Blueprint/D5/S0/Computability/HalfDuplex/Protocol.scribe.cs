using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class ProtocolDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/HalfDuplex/Protocol.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can private histories determine who speaks next without an agreed schedule?",
        H("One sender per round"),
        Blocks(
            Paragraph(Text(
                "Alice knows x and Bob knows y. They must both report f(x,y). "
                + "A classical protocol is a binary tree. Each internal node names a "
                + "speaker who sends one bit determined by that speaker’s input. "
                + "ClassicalComputes(f,h) requires worst-case depth at most h.")),
            Paragraph(Text(
                "In HalfDuplexComputes(f,h) the parties act simultaneously for exactly "
                + "h rounds. A sender records the bit sent. A listener records the other "
                + "party’s bit, or an arbitrary bit when both listen. The two arbitrary "
                + "bits can differ. Actions use the private input and local history, "
                + "while the final outputs use local histories alone. Correctness "
                + "is required for every adversary.")),
            Paragraph(Text(
                "WithOneSender(f,h) additionally requires exactly one sender at every "
                + "reachable round. The condition concerns actual pairs of histories. "
                + "It imposes no constraints on pairs that cannot arise.")),
            Paragraph(Text(
                "The operational definitions follow Lean4Human 9F5D. The simulation "
                + "adapts ProtocolSimulation by chronoai-shining. The rectangle "
                + "construction here proves the reverse implication for one sender. "
                + "Kuptsov’s Problem 2 concerns unrestricted protocols through "
                + "three rounds.")),
            Node("classical-iff-one-sender", "classical_iff_one_sender",
                "A private choice of speaker still gives a classical tree", true,
                "The simulation keeps the same classical node in both histories. "
                + "After reaching a leaf, Alice sends a dummy bit and Bob listens. "
                + "Conversely, fix the two histories on a rectangle of inputs. "
                + "On a nonempty rectangle, fix one of Bob’s inputs. The requirement "
                + "of exactly one sender fixes Alice’s role across the entire row set. "
                + "Fixing any one row then fixes Bob’s role on every column. "
                + "The transmitted bit splits only the speaker’s set, producing "
                + "two rectangles for the recursive construction. Empty branches "
                + "can use an output supplied by the protocol. At zero remaining "
                + "rounds the local output gives the correct leaf."),
            Node("classical-translates-half-duplex", "classical_translates_halfDuplex",
                "Classical simulation preserves the budget", false,
                "Keep the same protocol and its two correct outputs. Removing the "
                + "constraint on the number of senders leaves a legal adversarial "
                + "protocol for the same h rounds. This implication applies at "
                + "arbitrary depth. The converse with silence and simultaneous "
                + "sending needs a separate argument."))));

    private static DocumentBlock Node(string id, string name, string title, bool restricted,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(Statement(restricted))), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula All(string x, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), domain, body);

    private static Formula Computes(string name) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [F.Id("f"), F.Id("h")]);

    private static Formula Statement(bool restricted)
    {
        Formula type = Seq(Operatorname, Grp(F.Id("Type")));
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula function = new Formula.TypeArrow(F.Id("X"), new Formula.TypeArrow(F.Id("Y"), F.Id("Z")));
        Formula law = new Formula.Logic(Computes("ClassicalComputes"),
            restricted ? FormulaLogicOperator.Iff : FormulaLogicOperator.Implies,
            Computes(restricted ? "WithOneSender" : "HalfDuplexComputes"));
        return All("X", type, All("Y", type, All("Z", type, All("f", function, All("h", nat, law)))));
    }
}
