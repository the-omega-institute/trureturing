using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PulseControl;

internal sealed class CommonAxialPhaseMinimaxDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax";
    private const string VirtualZ = "D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite minimax rule for one axial phase shared by several pulse pairs.",
        H("Chapter 11.4 · One virtual Z for several pulse pairs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-axial-phase-minimax"),
                DeclarationHandle.Create(Module + ".common_axial_phase_minimax"),
                H("Finite candidates and attained family minimax"),
                StatementSource.FromAuthor(MinimaxFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The scenario index set is finite and nonempty. In each scenario the "
                        + "imaginary parts of u(i) and v(i) have unit norm and zero axial coordinate. "
                        + "The Hamilton pulse with axis u(i) and angle α(i) is cos(α(i)/2) "
                        + "+ sin(α(i)/2) Im(u(i)), and B(i) uses v(i) and β(i). The target is B(i)A(i). "
                        + "The corrected words are Z(A(i)B(i)) at the output, A(i)ZB(i) in the middle, "
                        + "and (A(i)B(i))Z at the input, with the rightmost lift acting first. "
                        + "An axial lift Z has unit norm and zero i and j coordinates.")),
                    Paragraph(Text("For each slot r, rows(r,A,B) takes the scalar and axial coordinates "
                        + "of the slot-relative lift C for each scenario. With P = BA and Q = AB, "
                        + "the three relative lifts are P Q̄, Ā P B̄, and Q̄ P in slot order. "
                        + "Write z for the axial coefficient of P and a₋ and a₊ for Re(A)Re(B) "
                        + "minus and plus Im(A) · Im(B). The end rows are (1 − 2z², 2za₋), "
                        + "so the input and output row functions coincide. The middle row is "
                        + "(1 − 2z², 2za₊), by "),
                        Ref(VirtualZ + ".virtualZ_correction"), Text(".")),
                    Paragraph(Text("In each slot the candidate set contains (1,0), every nonzero row, "
                        + "and the nonzero quarter-turns J(wᵢ − wⱼ) and J(wᵢ + wⱼ) for distinct "
                        + "scenario indices, where J(x,y) = (−y,x). The normalized score of a candidate "
                        + "is the minimum over scenarios of (wᵢ · c)² divided by c₁² + c₂². "
                        + "Replacing the quaternion lift Z by −Z or negating any row leaves the score fixed. A zero row forces "
                        + "every score in that slot to zero. The selected candidate c comes from either "
                        + "the output or the middle slot and scores at least as high as every candidate "
                        + "in all three slots. Its normalized lift is Zc = (c₁,0,0,c₂)/√(c₁² + c₂²).")),
                    Paragraph(Text("For any slot r and any axial Z, each scenario's worst squared "
                        + "Bloch chord over unit pure inputs is 4(1 − overlap(C,Z)²), where "
                        + "overlap(C,Z) = Re(C)Re(Z) + ImK(C)ImK(Z). The statement IsWorst includes "
                        + "both the bound at every unit pure input and equality at some such input. "
                        + "The family loss is 4 times one minus the smallest squared overlap. "
                        + "IsFamilyWorst bounds every scenario and input and includes equality for "
                        + "some scenario and unit pure input. For any axial Z this equality follows "
                        + "by taking a scenario with the smallest squared overlap and one of its "
                        + "maximizing inputs.")),
                    Paragraph(Text("On the unit circle the minimum squared projection has a "
                        + "maximum. If the maximum is zero, (1,0) attains it. At positive score, "
                        + "sign the active rows so their projections are positive. Two distinct "
                        + "signed active rows give a difference perpendicular to the maximizing "
                        + "line. If all signed active rows coincide, moving toward their common "
                        + "direction improves the minimum unless the line already points along "
                        + "that row. Finiteness preserves the strict gaps of inactive rows under "
                        + "a small move. This yields the candidate rule, and comparison of the "
                        + "two slot maxima gives the universal lower bound 4(1 − S) on family loss, "
                        + "where S is the selected normalized score. The selected slot and Zc "
                        + "attain that lower bound with an attaining scenario and input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-turn-pair-gap"),
                DeclarationHandle.Create(Module + ".half_turn_pair_gap"),
                H("Two half-turn pairs with a strict shared-phase gap"),
                StatementSource.FromAuthor(HalfTurnFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Both scenarios use the half-turn about i for A. Their B lifts "
                        + "are the half-turns about (2i + j)/√5 and (2i − j)/√5, indexed by true "
                        + "and false respectively. In either end slot the rows are (3/5, ±4/5). "
                        + "The middle slot exchanges those rows. For every scenario and every slot "
                        + "the corresponding row has unit length and lifts to an axial correction "
                        + "whose attained worst squared chord is zero.")),
                    Paragraph(Text("For one shared axial lift with scalar and axial coordinates "
                        + "(x,y), the shorter absolute projection is ||3x/5| − |4y/5||. "
                        + "Its maximum over x² + y² = 1 is 4/5, attained at (0,±1). "
                        + "Thus every shared axial lift in every slot has family loss at least "
                        + "36/25. The lift K = (0,0,0,1) is axial and in the output slot its "
                        + "attained family worst squared chord is exactly 36/25."))),
                DescribeRole.Theorem)),
        edges: [DocumentEdge.Dependency.Create(GidRef.Create(VirtualZ))]));

    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Quaternion = Seq(Mathbb, Grp(F.Id("H")), OpenBracket, Real, CloseBracket);
    private static readonly Formula Plane = Seq(Real, Sp, Times, Sp, Real);
    private static readonly Formula Slot = Name("Slot");
    private static readonly Formula Output = Name("output");
    private static readonly Formula Middle = Name("middle");
    private static readonly Formula Input = Name("input");

    private static Formula MinimaxFormula()
    {
        Formula j = F.Id("J"), i = F.Id("i"), u = F.Id("u"), v = F.Id("v");
        Formula a = F.Id("A"), b = F.Id("B"), s = F.Id("s"), r = F.Id("r");
        Formula c = F.Id("c"), d = F.Id("d"), z = F.Id("Z");
        Formula selected = NormalizedScore(s, a, b, c);
        Formula minimum = Loss(selected);
        Formula phase = Call("axialPhase", c);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, Typed("J", Name("Type")), Sp, Instance("Fintype", j), Sp,
                Instance("Nonempty", j), Comma),
            Seq(Forall, Sp, Typed("u", Arrow(j, Quaternion)), Sp, Typed("v", Arrow(j, Quaternion)),
                Sp, Typed(Alpha, Arrow(j, Real)), Sp, Typed(Beta, Arrow(j, Real)), Comma),
            Seq(AxisCondition(j, u, "normSq", "im", D(1)), Sp, Land, Sp,
                AxisCondition(j, v, "normSq", "im", D(1)), Sp, Land),
            Seq(AxisCondition(j, u, "imK", null, D(0)), Sp, Land, Sp,
                AxisCondition(j, v, "imK", null, D(0)), Sp, Rightarrow),
            Seq(Let(a, Fn(i, Call("pulse", Apply(u, i), Apply(Alpha, i)))), Sp,
                Let(b, Fn(i, Call("pulse", Apply(v, i), Apply(Beta, i))))),
            Seq(EqTo(Rows(Input, a, b), Rows(Output, a, b)), Sp, Land),
            Seq(Exists, Sp, Typed("s", Slot), Sp, Typed("c", Plane), Comma, Sp, Open,
                Paren(Seq(EqTo(s, Output), Sp, Lor, Sp, EqTo(s, Middle))), Sp, Land, Sp,
                Candidate(c, s, a, b), Sp, Land),
            Seq(Paren(Quantify(FormulaQuantifier.ForAll, [Bound("r", Slot), Bound("d", Plane)],
                Implies(Candidate(d, r, a, b), Le(NormalizedScore(r, a, b, d), selected)))),
                Sp, Land, Sp, Call("IsAxial", phase), Sp, Land),
            Seq(Open, Forall, Sp, Typed("r", Slot), Sp, Typed("Z", Quaternion), Comma, Sp,
                Call("IsAxial", z), Sp, Rightarrow, Sp, Open),
            Seq(Paren(Quantify(FormulaQuantifier.ForAll, [Bound("i", j)],
                ScenarioWorst(a, b, i, r, z, Loss(new Formula.Power(
                    Call("overlap", Call("slotRelative", r, Apply(a, i), Apply(b, i)), z), D(2)))))),
                Sp, Land),
            Seq(Call("IsFamilyWorst", a, b, r, z, Call("familyLoss", a, b, r, z)), Sp, Land, Sp,
                Le(minimum, Call("familyLoss", a, b, r, z)), Close, Close, Sp, Land),
            Seq(Call("IsFamilyWorst", a, b, s, phase, minimum), Close),
        ]));
    }

    private static Formula HalfTurnFormula()
    {
        Formula i = F.Id("i"), u = F.Id("u"), v = F.Id("v"), a = F.Id("A"), b = F.Id("B");
        Formula k = F.Id("K"), s = F.Id("s"), z = F.Id("Z");
        Formula boolType = Name("Bool");
        Formula invRoot = new Formula.Fraction(D(1), Seq(Sqrt, Grp(D(5))));
        Formula iAxis = Tuple(D(0), D(1), D(0), D(0));
        Formula jCoord = Seq(Name("if"), Sp, i, Sp, Name("then"), Sp, invRoot, Sp,
            Name("else"), Sp, F.Minus, invRoot);
        Formula bound = new Formula.Fraction(D(3, 6), D(2, 5));
        Formula individual = Quantify(FormulaQuantifier.ForAll, [Bound("i", boolType), Bound("s", Slot)],
            Quantify(FormulaQuantifier.Exists, [Bound("Z", Quaternion)],
                And(Call("IsAxial", z), ScenarioWorst(a, b, i, s, z, D(0)))));
        Formula lower = Quantify(FormulaQuantifier.ForAll, [Bound("s", Slot), Bound("Z", Quaternion)],
            Implies(Call("IsAxial", z), Le(bound, Call("familyLoss", a, b, s, z))));
        return Disp(new Formula.Aligned([
            Seq(Let(Typed(u, Quaternion), iAxis), Sp, Let(Typed(v, Arrow(boolType, Quaternion)),
                Fn(i, Tuple(D(0), Mul(D(2), invRoot), jCoord, D(0))))),
            Seq(Let(Typed(a, Arrow(boolType, Quaternion)), Fn(i, Call("pulse", u, Pi))), Sp,
                Let(Typed(b, Arrow(boolType, Quaternion)), Fn(i, Call("pulse", Apply(v, i), Pi))), Sp,
                Let(Typed(k, Quaternion), Tuple(D(0), D(0), D(0), D(1)))),
            Seq(Paren(individual), Sp, Land),
            Seq(Paren(lower), Sp, Land),
            And(Call("IsAxial", k), Call("IsFamilyWorst", a, b, Output, k, bound)),
        ]));
    }

    private static Formula AxisCondition(Formula j, Formula axes, string coordinate, string? inner, Formula value)
    {
        Formula at = Apply(axes, F.Id("i"));
        Formula expression = Call(coordinate, inner is null ? at : Call(inner, at));
        return Paren(Quantify(FormulaQuantifier.ForAll, [Bound("i", j)], EqTo(expression, value)));
    }

    private static Formula ScenarioWorst(Formula a, Formula b, Formula i, Formula s, Formula z, Formula loss) =>
        Call("IsWorst", Mul(Apply(b, i), Apply(a, i)), Call("word", s, Apply(a, i), Apply(b, i), z), loss);

    private static Formula NormalizedScore(Formula s, Formula a, Formula b, Formula c) =>
        Call("normalizedScore", Rows(s, a, b), c);

    private static Formula Rows(Formula s, Formula a, Formula b) => Call("rows", s, a, b);

    private static Formula Candidate(Formula c, Formula s, Formula a, Formula b) =>
        Seq(c, Sp, InMacro, Sp, Call("candidates", Rows(s, a, b)));

    private static Formula Loss(Formula score) =>
        Mul(D(4), Paren(new Formula.Binary(D(1), FormulaBinaryOperator.Subtract, score)));

    private static Formula Let(Formula name, Formula value) =>
        Seq(Name("let"), Sp, name, Sp, Colon, Eq, Sp, value, Comma);

    private static Formula Fn(Formula variable, Formula body) =>
        Paren(Seq(LambdaLower, Sp, variable, Sp, Mapsto, Sp, body));

    private static Formula Tuple(Formula a, Formula b, Formula c, Formula d) =>
        Paren(Seq(a, Comma, Sp, b, Comma, Sp, c, Comma, Sp, d));

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);

    private static Formula Typed(string name, Formula type) => Typed(F.Id(name), type);
    private static Formula Typed(Formula name, Formula type) => Paren(Seq(name, Sp, Colon, Sp, type));
    private static Formula Instance(string name, Formula type) => Seq(OpenBracket, Call(name, type), CloseBracket);
    private static Formula Quantify(FormulaQuantifier q, Formula.BoundVariable[] vars, Formula body) =>
        new Formula.BindMany(q, [.. vars], body);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Apply(Formula fn, Formula at) => new Formula.Apply(fn, [at]);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Arrow(Formula domain, Formula codomain) => new Formula.TypeArrow(domain, codomain);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
}
