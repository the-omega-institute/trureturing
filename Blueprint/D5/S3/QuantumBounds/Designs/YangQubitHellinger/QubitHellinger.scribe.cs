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
            Describe.Lean(
                DescribeId.Create("exact-weighted-qubit-design"),
                DeclarationHandle.Create(Owner + "ExactQubitDesign"),
                H("Exactness at every order up to the design strength"),
                StatementSource.FromAuthor(Disp(DesignFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section II.2 and Eq. (2) require a finite family of strictly positive design "
                    + "weights of sum one and unit complex kets. The moment is required for every "
                    + "positive order through t. The normalized symmetric projector has denominator "
                    + "n plus one at order n in dimension two. The first moment normalizes the "
                    + "single-copy effects. The fourth moment, when available, is transported to "
                    + "the basis of four qubit factors."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("effects-sum"),
                DeclarationHandle.Create(Owner + "design_effects_sum"),
                H("The single-copy effects sum to the identity"),
                StatementSource.FromAuthor(Disp(EffectsSumFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section II.2 states the identity for the associated effects. "
                    + "At order one every permutation fixes each word, so the right side of the "
                    + "design moment is half the identity. Multiplying by two gives the sum of "
                    + "the single-copy effects."))), DescribeRole.Theorem),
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
                + "is thirteen times infidelity times one minus infidelity, divided by 480. "
                + "Orthogonal kets have infidelity one, giving a squared distance of at least 163/480."),
            Theorem("identical-qubit-states", "equal_state_case",
                "Coincident density matrices give zero distance and infidelity", EqualStateFormula(),
                "Equal densities give equal Born masses outcome by outcome. The square-root differences are all zero. The common unit-state density is idempotent of trace one, so infidelity is zero."),
            Theorem("higher-order-qubit-guarantee", "higher_order_guarantee",
                "The qubit coefficient in Proposition 13 can be increased", BoundFormula(true),
                "At dimension two, the rising factorial (d minus two) with index k minus one in "
                + "Eq. (64) vanishes for k at least three. The source coefficient is one third. "
                + "The order conditions imply t is at least four, so the same design and the same "
                + "single-copy measurement admit a uniform coefficient larger by 1/160. The first "
                + "design moment makes each of the two Born mass functions sum to one."))));

    private static DocumentBlock Theorem(string id, string name, string heading,
        Formula statement, string narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(heading), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(narrative))),
            DescribeRole.Theorem,
            name == "qubit_design_hellinger" ? new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("yang-xiao-zhu-2026-qubit-hellinger"), ResolutionKind.Proved) : null);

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

    private static Formula EqualStateFormula()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), Seq(Mathbb, Grp(F.Id("C"))));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var unitX = Equal(Call("dotProduct", Call("star", x), x), D(1));
        var sameDensity = Equal(Call("rankOneDensity", x), Call("rankOneDensity", y));
        var result = And(Equal(Call("infidelity", x, y), D(0)),
            Equal(Call("hellingerSq", Probabilities(x), Probabilities(y)), D(0)));
        return FiniteOutcomes(All("w", new Formula.TypeArrow(Iota, real),
            All("psi", new Formula.TypeArrow(Iota, vector), All("x", vector, All("y", vector,
                ImpliesFormula(unitX, ImpliesFormula(sameDensity, result)))))));
    }

    private static Formula EffectsSumFormula()
    {
        var t = F.Id("t");
        var w = F.Id("w");
        var psi = F.Id("psi");
        var i = F.Id("i");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), Seq(Mathbb, Grp(F.Id("C"))));
        return FiniteOutcomes(All("t", nat, All("w", new Formula.TypeArrow(Iota, real),
            All("psi", new Formula.TypeArrow(Iota, vector), ImpliesFormula(AtMost(D(1), t),
                ImpliesFormula(Call("ExactQubitDesign", t, w, psi),
                    Equal(SumOutcomes(Call("effect", Call("w", i), Call("psi", i))), D(1))))))));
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

    private static Formula Both(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.And, Seq(Open, right, Close));

    private static Formula SumOutcomes(Formula body) =>
        Seq(Sum, Underscore, Grp(F.Id("i"), Colon, Sp, Iota), Sp, body);

    private static Formula DesignFormula()
    {
        var t = F.Id("t");
        var n = F.Id("n");
        var i = F.Id("i");
        var w = F.Id("w");
        var psi = F.Id("psi");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), complex);
        var wi = Call("w", i);
        var psiI = Call("psi", i);
        var positive = All("i", Iota, new Formula.Relation(D(0), FormulaRelationOperator.LessThan, wi));
        var total = Equal(SumOutcomes(wi), D(1));
        var unit = All("i", Iota, Equal(Call("dotProduct", Call("star", psiI), psiI), D(1)));
        var equation = Equal(
            SumOutcomes(Call("smul", Seq(Open, wi, Colon, Sp, complex, Close),
                Call("tensorPower", n, Call("rankOneDensity", psiI)))),
            Call("smul", new Formula.Fraction(D(1), Add(n, D(1))), Call("symmetricProjector", n)));
        var moment = All("n", nat, ImpliesFormula(AtMost(D(1), n),
            ImpliesFormula(AtMost(n, t), equation)));
        var body = new Formula.Logic(Call("ExactQubitDesign", t, w, psi), FormulaLogicOperator.Iff,
            Both(positive, Both(total, Both(unit, moment))));
        return FiniteOutcomes(All("t", nat, All("w", new Formula.TypeArrow(Iota, real),
                All("psi", new Formula.TypeArrow(Iota, vector), body))));
    }
}
