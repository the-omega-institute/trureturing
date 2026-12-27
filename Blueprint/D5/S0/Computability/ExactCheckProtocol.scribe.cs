using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability;

internal sealed class ExactCheckProtocolDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/ExactCheckProtocol.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compatible rows characterize valid blocks and give ten labels in three rounds.",
        H("Half-duplex blocks with exact receipt checks"),
        Blocks(
            Paragraph(Text(
                "Each player chooses a schedule of d actions from the player's own label. "
                + "Sending a bit imposes no check. Listening requires a specified bit. "
                + "Two simultaneous sends are lost. A single listener hears the sent bit. "
                + "When both players listen, an adversary supplies their two bits independently. "
                + "Even after a failed check, the schedules stay fixed.")),
            Paragraph(Text(
                "Each player takes the conjunction of all local checks. Two additional directed "
                + "rounds exchange these pass bits. Both players output their conjunction. "
                + "Write I for the label type, p for the two schedules and Noise for the "
                + "sequences of adversarial bit pairs.")),
            Entry("valid", "Valid", "An adversary-independent fooling family", Validity(),
                "Every ordered pair of labels must give the same outputs under all noise. "
                + "Equal labels must give two positive answers. For distinct labels at least "
                + "one order must give two negative answers under all noise.", DescribeRole.Definition),
            Paragraph(Text(
                "On a diagonal input the players can both send, or one sends and the other "
                + "expects exactly that bit. Number the four send pairs 00, 01, 10, 11 from "
                + "zero through three. Letters four and five describe Alice sending zero or "
                + "one to Bob, and six and seven describe Bob sending zero or one to Alice. "
                + "A row is a word of length d in these eight letters.")),
            Entry("compatible", "Compatible", "Tests in both directions", Compatibility(),
                "Use Alice's actions from the first row and Bob's from the second. Silent "
                + "means that both listen in some round. Mismatch means that a lone listener "
                + "receives the wrong bit in some round. The first two implications enforce "
                + "determinism in each direction. The last clause separates the labels.",
                DescribeRole.Definition),
            Entry("family", "Family", "Pairwise compatibility", Family(),
                "Test all distinct labels. A row has no mismatch with itself, so compatible "
                + "rows at distinct labels must also be distinct words.", DescribeRole.Definition),
            Entry("valid-iff-compatible-rows", "valid_iff_compatible_rows",
                "Reconstructing the schedules from rows", Characterization(),
                "A mismatch forces rejection. In its absence, the adversary can choose "
                + "all expected bits and force acceptance. If both players ever listen, one "
                + "wrong noise bit can then force rejection instead. Applied on the diagonal "
                + "this leaves exactly the eight letters. Reading their two components "
                + "recovers both schedules, even at off-diagonal inputs. Conversely the "
                + "two directional tests make the decoded output independent of the adversary, "
                + "and separation supplies a rejecting order for every unequal pair.",
                DescribeRole.Theorem),
            Entry("ten-labels-valid", "ten_labels_valid", "Ten labels in three data rounds",
                Disp(Call("Valid", Call("decoded", V("tenRows")))),
                "Take the five pairs (0,4), (2,5), (4,2), (5,0) and (7,7). In this order append "
                + "four to each, then append five to each in the same order. The resulting "
                + "ten words pass both directional tests for every pair of distinct indices. "
                + "The reconstruction theorem gives a valid protocol with three data rounds "
                + "and two further rounds for exchanging pass bits.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string name, string title, Formula statement,
        string proof, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(statement), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), role);

    private static Formula Validity()
    {
        Formula p = V("p"), i = V("i"), j = V("j"), z = V("z"), y = V("y");
        var noise = Call("Noise", V("d"));
        Formula Out(Formula a, Formula b, Formula n) => Call("outputs", p, a, b, n);
        Formula Answer(string value) => Par(Seq(V(value), Comma, Sp, V(value)));
        Formula Pairs(Formula test) => All("i", V("I"), All("j", V("I"), test));
        Formula Reject(Formula a, Formula b) =>
            Par(All("z", noise, Equal(Out(a, b, z), Answer("false"))));
        var stable = Pairs(All("z", noise, All("y", noise, Equal(Out(i, j, z), Out(i, j, y)))));
        var diagonal = All("i", V("I"), All("z", noise, Equal(Out(i, i, z), Answer("true"))));
        var separate = Pairs(Implies(Distinct(i, j), Par(Or(Reject(i, j), Reject(j, i)))));
        return BindProtocol(Iff(Call("Valid", p), Par(And(Par(stable), And(Par(diagonal), Par(separate))))));
    }

    private static Formula Compatibility()
    {
        Formula u = V("u"), v = V("v"), row = Call("Row", V("d"));
        var a = Call("Mismatch", u, v);
        var b = Call("Mismatch", v, u);
        var tests = And(Par(Implies(Call("Silent", u, v), a)),
            And(Par(Implies(Call("Silent", v, u), b)), Par(Or(a, b))));
        return Disp(All("d", Nat(), All("u", row, All("v", row,
            Iff(Call("Compatible", u, v), Par(tests))))));
    }

    private static Formula Family()
    {
        Formula i = V("i"), j = V("j");
        var criterion = Implies(Distinct(i, j), Call("Compatible", Call("w", i), Call("w", j)));
        var test = All("i", V("I"), All("j", V("I"), criterion));
        return BindDimensions(All("w", Rows(), Iff(Call("Family", V("w")), Par(test))));
    }

    private static Formula Characterization()
    {
        var w = V("w");
        var properties = And(Equal(Call("decoded", w), V("p")),
            And(Call("Injective", w), Call("Family", w)));
        return BindProtocol(Iff(Call("Valid", V("p")), Exists("w", Rows(), Par(properties))));
    }

    private static Formula BindProtocol(Formula body) =>
        BindDimensions(All("p", Call("Protocol", V("I"), V("d")), body));
    private static Formula BindDimensions(Formula body) =>
        Disp(All("I", Seq(Operatorname, Grp(V("Type"))), All("d", Nat(), body)));
    private static Formula Rows() => Par(new Formula.TypeArrow(V("I"), Call("Row", V("d"))));
    private static Formula V(string name) => F.Id(name);
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Distinct(Formula a, Formula b) => Seq(a, Sp, Neq, Sp, b);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
