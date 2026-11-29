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
                + "real trace overlap of the pure-state density matrices. Zero Born masses are permitted by the square-root estimate. The fourth-moment "
                + "contraction uses identities in unused factors. Write B and v for the real "
                + "trace pairings of each design projector with the difference and the centered "
                + "sum of the two densities. The design-weighted moments of B squared, B squared "
                + "times v, B squared times v squared, and B to the fourth power are respectively "
                + "infidelity over three, zero, infidelity times one minus infidelity over "
                + "fifteen, and infidelity squared over five. The weighted pointwise "
                + "estimate gives the polynomial bound. Its difference from the linear bound "
                + "is thirteen times infidelity times one minus infidelity, divided by 480."),
            Theorem("identical-qubit-states", "equal_state_case",
                "Coincident density matrices give zero distance and infidelity", EndpointFormula(false),
                "Equal densities give equal Born masses outcome by outcome. The square-root differences are all zero. The common unit-state density is idempotent of trace one, so infidelity is zero."),
            Theorem("orthogonal-qubit-states", "orthogonal_state_case",
                "Orthogonal kets give infidelity one", EndpointFormula(true),
                "The trace overlap is the squared modulus of the inner product. Orthogonality makes that overlap zero, so substitution into the general bound gives the stated distance guarantee."),
            Theorem("higher-order-qubit-guarantee", "higher_order_guarantee",
                "The qubit coefficient in Proposition 13 can be increased", BoundFormula(true),
                "At dimension two, the rising factorial (d minus two) with index k minus one in "
                + "Eq. (64) vanishes for k at least three. The source coefficient is one third. "
                + "The order conditions imply t is at least four, so the same design and the same "
                + "single-copy measurement gain one part in 160 in the uniform coefficient. The first "
                + "design moment makes each of the two Born mass functions sum to one."))));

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

    private static Formula EndpointFormula(bool orthogonal)
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var t = F.Id("t");
        var w = F.Id("w");
        var psi = F.Id("psi");
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), complex);
        var epsilon = Call("infidelity", x, y);
        var distance = Call("hellingerSq", Probabilities(x), Probabilities(y));
        var unitX = Equal(Call("dotProduct", Call("star", x), x), D(1));
        var unitY = Equal(Call("dotProduct", Call("star", y), y), D(1));
        var endpoint = orthogonal
            ? Equal(Call("dotProduct", Call("star", x), y), D(0))
            : Equal(Call("density", x), Call("density", y));
        var result = new Formula.Logic(Equal(epsilon, orthogonal ? D(1) : D(0)),
            FormulaLogicOperator.And, orthogonal
                ? AtMost(new Formula.Fraction(D(1, 6, 3), D(4, 8, 0)), distance)
                : Equal(distance, D(0)));
        var states = All("x", vector, All("y", vector, ImpliesFormula(unitX, orthogonal
            ? ImpliesFormula(unitY, ImpliesFormula(endpoint, result))
            : ImpliesFormula(endpoint, result))));
        var design = orthogonal ? ImpliesFormula(Call("ExactQubitDesign", t, w, psi), states) : states;
        var inputs = All("w", new Formula.TypeArrow(Iota, real),
            All("psi", new Formula.TypeArrow(Iota, vector), design));
        return FiniteOutcomes(orthogonal
            ? All("t", Seq(Mathbb, Grp(F.Id("N"))), ImpliesFormula(AtMost(D(4), t), inputs))
            : inputs);
    }

    private static Formula FiniteOutcomes(Formula body) =>
        Seq(Forall, Sp, Seq(Open, Iota, Colon, Sp, F.Id("Type"), Close), Sp,
            OpenBracket, Call("Fintype", Iota), CloseBracket, Comma, Sp, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Normalized(Formula state)
    {
        var i = F.Id("i");
        var sum = Seq(Sum, Underscore, Grp(i, Colon, Sp, Iota), Sp,
            Call("born", state, Call("w", i), Call("psi", i)));
        return Equal(sum, D(1));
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
        var conclusion = propositionThirteen
            ? And(improved, And(Normalized(x), Normalized(y)))
            : And(linear, nonlinear);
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
        return FiniteOutcomes(order);
    }
}
