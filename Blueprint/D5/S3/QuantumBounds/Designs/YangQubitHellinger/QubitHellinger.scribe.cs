using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class QubitHellingerDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/yang2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Improve the higher-order Hellinger guarantee for positively weighted exact qubit designs.",
        H("Hellinger separation for exact qubit designs"),
        Blocks(
            Theorem("weighted-qubit-design-hellinger", "qubit_design_hellinger",
                "Fourth-order exactness yields both Hellinger bounds", BoundFormula(false),
                "The effects are twice the positive design weights times the unit-ket projectors. "
                + "The Born masses use these effects on a single copy. The distance is the sum of "
                + "squared square-root differences in Eq. (50), and infidelity is one minus the "
                + "real trace overlap of the pure-state density matrices. The fourth-moment "
                + "contraction, with identities in unused factors, supplies the degree-two, "
                + "degree-three and two degree-four overlap moments. The weighted pointwise "
                + "estimate gives the polynomial bound. Its difference from the linear bound "
                + "is thirteen times infidelity times one minus infidelity, divided by 480."),
            Theorem("higher-order-qubit-guarantee", "higher_order_guarantee",
                "The qubit coefficient in Proposition 13 can be increased", BoundFormula(true),
                "At dimension two, the rising factorial (d minus two) with index k minus one in "
                + "Eq. (64) vanishes for k at least three. The source coefficient is one third. "
                + "The order conditions imply t is at least four, so the same design and the same "
                + "single-copy measurement gain one part in 160 in the uniform coefficient."))));

    private static DocumentBlock Theorem(string id, string name, string heading,
        Formula statement, string narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(heading), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(narrative))),
            DescribeRole.Theorem);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Bind(name, type), Comma, Sp, body);

    private static Formula Bind(string name, Formula type) =>
        Seq(Open, F.Id(name), Colon, Sp, type, Close);

    private static Formula ImpliesFormula(Formula premise, Formula result) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, result);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Probabilities(Formula state)
    {
        var i = F.Id("i");
        return Seq(Open, Lambda, Sp, Bind("i", Iota), Comma, Sp,
            Call("born", state, Call("w", i), Call("psi", i)), Close);
    }

    private static Formula BoundFormula(bool propositionThirteen)
    {
        var t = F.Id("t");
        var k = F.Id("k");
        var w = F.Id("w");
        var psi = F.Id("psi");
        var x = F.Id("x");
        var y = F.Id("y");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), complex);
        var epsilon = Call("infidelity", x, y);
        var distance = Call("hellingerSq", Probabilities(x), Probabilities(y));
        var linear = AtMost(Multiply(new Formula.Fraction(D(1, 6, 3), D(4, 8, 0)), epsilon),
            distance);
        var nonlinear = AtMost(new Formula.Fraction(
            Multiply(epsilon, Subtract(D(1, 7, 6), Multiply(D(1, 3), epsilon))), D(4, 8, 0)),
            distance);
        var improved = AtMost(Multiply(Add(new Formula.Fraction(D(1), D(3)),
            new Formula.Fraction(D(1), D(1, 6, 0))), epsilon), distance);
        var conclusion = propositionThirteen ? improved :
            new Formula.Logic(linear, FormulaLogicOperator.And, nonlinear);
        var unitX = Equal(Call("dotProduct", Call("star", x), x), D(1));
        var unitY = Equal(Call("dotProduct", Call("star", y), y), D(1));
        var inputs = All("w", new Formula.TypeArrow(Iota, real),
            All("psi", new Formula.TypeArrow(Iota, vector),
            ImpliesFormula(Call("ExactQubitDesign", t, w, psi),
                All("x", vector, All("y", vector,
                    ImpliesFormula(unitX, ImpliesFormula(unitY, conclusion)))))));
        var order = propositionThirteen
            ? All("k", nat, All("t", nat, ImpliesFormula(AtMost(D(3), k),
                ImpliesFormula(AtMost(Subtract(Multiply(D(2), k), D(1)), t), inputs))))
            : All("t", nat, ImpliesFormula(AtMost(D(4), t), inputs));
        return Seq(Forall, Sp, Seq(Open, Iota, Colon, Sp, F.Id("Type"), Close), Sp,
            OpenBracket, Call("Fintype", Iota), CloseBracket, Comma, Sp, order);
    }
}
