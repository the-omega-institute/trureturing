using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Decision;

internal sealed class ScarceBudgetValueSelectionDocument
    : IScribeDocumentDefinition
{
    private const string DeclarationPrefix =
        "D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximal bundles are indicator optima; finite panels miss one iff targets escape.",
        H("Scarce Budgets and Value Selection"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("total-value"),
                DeclarationHandle.Create(DeclarationPrefix + "totalValue"),
                H("Total value of a bundle"),
                StatementSource.FromAuthor(TotalValueFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A valuation assigns a natural number to each target, and a finite bundle "
                        + "is valued by the sum over its targets."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("unique-best"),
                DeclarationHandle.Create(DeclarationPrefix + "UniqueBest"),
                H("Unique best feasible bundle"),
                StatementSource.FromAuthor(UniqueBestFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The feasibility predicate is arbitrary. A unique best bundle is feasible "
                        + "and strictly beats every other feasible bundle, so no tie is "
                        + "allowed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("affordable"),
                DeclarationHandle.Create(DeclarationPrefix + "Affordable"),
                H("Affordable bundle"),
                StatementSource.FromAuthor(AffordableFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Costs and the budget are natural numbers. A target of cost zero is called "
                        + "free; a target whose own cost is within the budget is affordable on "
                        + "its own."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("indicator-value"),
                DeclarationHandle.Create(DeclarationPrefix + "indicatorValue"),
                H("Indicator valuation of a bundle"),
                StatementSource.FromAuthor(IndicatorValueFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The indicator valuation gives one unit to each target of the bundle and "
                        + "nothing to any other target. Membership is decided classically."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(DeclarationPrefix + "result"),
                H("Valuation selection under a budget"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the headline theorem of the module. It holds for every cost "
                            + "function and every budget, with no further hypothesis.")),
                    Paragraph(Text(
                        "First clause: a bundle is maximal among affordable bundles exactly when "
                            + "its own indicator valuation makes it the unique best affordable "
                            + "bundle.")),
                    Paragraph(Text(
                        "Second clause: a finite panel of valuations selects only finitely many "
                            + "unique best affordable bundles, and at most as many as the panel "
                            + "has valuations, because one valuation has at most one unique "
                            + "best.")),
                    Paragraph(Text(
                        "Third clause: two distinct maximal affordable bundles exist exactly "
                            + "when free targets are finite and no single affordable bundle "
                            + "contains every target that is affordable on its own.")),
                    Paragraph(Text(
                        "Fourth clause: every finite panel of valuations misses some bundle "
                            + "that is the unique best of its own indicator valuation exactly "
                            + "when free targets are finite and every finite list of targets "
                            + "omits some target that is affordable on its own.")),
                    Paragraph(Text(
                        "For the fourth clause, a finite list containing every target "
                            + "affordable on its own confines all affordable bundles to its "
                            + "subsets, and the panel of indicator valuations of those subsets "
                            + "then misses nothing. In the other direction, the panel selects "
                            + "finitely many bundles by the second clause; a target outside "
                            + "their union extends to a maximal affordable bundle that the panel "
                            + "does not select, and the first clause makes it the unique best "
                            + "of its indicator valuation. With unit costs on the natural "
                            + "numbers and budget one, the right-hand side holds; this instance "
                            + "is compiled in the module.")),
                    Paragraph(
                        Text("Related results: "),
                        Ref("D5/S3/ConceptDynamics/Reversibility/WaitingValueReversibility."
                            + "waiting_value_from_information_and_option_preservation"),
                        Text(", "),
                        Ref("D5/S3/ConceptDynamics/Governance/FiniteAcyclicJudgingGraphRoot."
                            + "finite_acyclic_judging_graph_has_root"),
                        Text(", "),
                        Ref("D5/S3/ConceptDynamics/Decision/ArbitraryPredictionOppositeOptima."
                            + "arbitrary_prediction_opposite_unique_optima"),
                        Text(" and "),
                        Ref("D5/S3/Quantum/AURICOmega/OmegaArithmeticHorizon."
                            + "euclid_prime_escape"),
                        Text("."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("maximal-iff-unique-best"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "maximal_iff_uniqueBest_indicatorValue"),
                H("Maximal feasible bundles are exactly unique optima of valuations"),
                StatementSource.FromAuthor(MaximalFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Maximality is inclusion-maximality among feasible bundles. If a "
                            + "bundle is maximal, its own indicator valuation values any other "
                            + "feasible bundle by the size of its overlap with the bundle, "
                            + "and that overlap is a proper subset; so the indicator valuation "
                            + "already makes the bundle the unique best. Conversely, a feasible "
                            + "proper superset would have at least the same total value under "
                            + "any natural-number valuation, contradicting strict optimality.")),
                    Paragraph(Text(
                        "Rationalizing a choice by a valuation is a classical theme of "
                            + "revealed-preference theory, and optimizing linear objectives over "
                            + "families of feasible sets is a classical theme of combinatorial "
                            + "optimization; the equivalences here are elementary instances of "
                            + "both.")),
                    Paragraph(Text(
                        "The values must be nonnegative. With integer values the converse "
                            + "fails: on one target with every bundle feasible, value minus one "
                            + "makes the empty bundle the unique best although it is not "
                            + "maximal. This example has not been compiled."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("free-finite-iff-extension"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "free_finite_iff_affordable_extends_to_uniqueBest"),
                H("Every affordable bundle extends to a unique best exactly when free targets "
                    + "are finite"),
                StatementSource.FromAuthor(ExtensionFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "When the free targets are finite, the size of an affordable bundle "
                            + "is at most the number of free targets plus the budget, since each "
                            + "other target costs at least one. Among the affordable supersets "
                            + "of a given bundle one of largest size therefore exists; it has no "
                            + "proper affordable extension, and the previous theorem turns it "
                            + "into a unique best.")),
                    Paragraph(Text(
                        "When the free targets are infinite, a free target outside any bundle "
                            + "can be added at no cost, so no affordable bundle is maximal and "
                            + "no valuation has a unique best affordable bundle, not even one "
                            + "extending the empty bundle. The statement has no other "
                            + "hypothesis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scarce-pair"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "scarce_pair_exclusion_and_opposite_uniqueBest"),
                H("A scarce pair forces opposite unique bests"),
                StatementSource.FromAuthor(ScarcePairFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For two distinct targets, never sharing an affordable bundle is "
                            + "equivalent to their costs together exceeding the budget. "
                            + "Distinctness is needed: if the two targets coincide and the "
                            + "budget is at least its cost but below twice its cost, the scarcity "
                            + "inequality holds while the singleton bundle is affordable.")),
                    Paragraph(Text(
                        "In the scarce case, if each target is affordable on its own and free "
                            + "targets are finite, each target extends to a maximal affordable "
                            + "bundle, which then omits the other target and is the unique best "
                            + "of its indicator valuation. Each added hypothesis is needed: a "
                            + "target above the budget lies in no affordable bundle, and with "
                            + "infinitely many free targets no unique best exists.")),
                    Paragraph(Text(
                        "The opposite unique bests do not imply scarcity. With exactly three "
                            + "targets, of costs one, one and two, and budget three, the two "
                            + "unit-cost targets fit together, yet the bundles pairing each of "
                            + "them with the cost-two target are maximal and are unique bests "
                            + "that keep one and drop the other. This example has not been "
                            + "compiled."))),
                DescribeRole.Theorem))));

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Relation(
        Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Arrow(Formula domain, Formula codomain) =>
        new Formula.TypeArrow(domain, codomain);

    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);

    private static Formula ForAll(Formula body, params Formula.BoundVariable[] variables) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);

    private static Formula Exists(Formula body, params Formula.BoundVariable[] variables) =>
        new Formula.BindMany(FormulaQuantifier.Exists, [.. variables], body);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Carrier => F.Id("T");

    private static Formula Bundles => Call("Finset", Carrier);

    private static Formula Valuations => Arrow(Carrier, Naturals);

    private static Formula SumOver(Formula target, Formula bundle, Formula summand) =>
        Seq(Sum, Underscore, Grp(Seq(target, Sp, InMacro, Sp, bundle)), Sp, summand);

    private static Formula UniqueBest(Formula feasible, Formula value, Formula bundle) =>
        Call("UniqueBest", feasible, value, bundle);

    private static Formula AffordableFamily => Call("Affordable", F.Id("c"), F.Id("B"));

    private static Formula FreeTargets => new Formula.SetBuilder(
        Relation(Apply(F.Id("c"), F.Id("t")), FormulaRelationOperator.Equal, D(0)),
        F.Id("t"),
        Carrier);

    private static Formula TotalValueFormula()
    {
        Formula value = F.Id("v");
        Formula bundle = F.Id("S");
        return Disp(ForAll(
            Relation(
                Call("totalValue", value, bundle),
                FormulaRelationOperator.Equal,
                SumOver(F.Id("t"), bundle, Apply(value, F.Id("t")))),
            Bound("T", F.Id("Type")),
            Bound("v", Valuations),
            Bound("S", Bundles)));
    }

    private static Formula UniqueBestFormula()
    {
        Formula feasible = F.Id("P");
        Formula value = F.Id("v");
        Formula bundle = F.Id("S");
        Formula other = F.Id("R");
        Formula beats = ForAll(
            Implies(
                Apply(feasible, other),
                Implies(
                    Relation(other, FormulaRelationOperator.NotEqual, bundle),
                    Relation(
                        Call("totalValue", value, other),
                        FormulaRelationOperator.LessThan,
                        Call("totalValue", value, bundle)))),
            Bound("R", Bundles));
        return Disp(ForAll(
            Iff(UniqueBest(feasible, value, bundle), And(Apply(feasible, bundle), beats)),
            Bound("T", F.Id("Type")),
            Bound("P", Arrow(Bundles, F.Id("Prop"))),
            Bound("v", Valuations),
            Bound("S", Bundles)));
    }

    private static Formula AffordableFormula()
    {
        Formula cost = F.Id("c");
        Formula bundle = F.Id("S");
        return Disp(ForAll(
            Iff(
                Call("Affordable", cost, F.Id("B"), bundle),
                Relation(
                    SumOver(F.Id("t"), bundle, Apply(cost, F.Id("t"))),
                    FormulaRelationOperator.LessThanOrEqual,
                    F.Id("B"))),
            Bound("T", F.Id("Type")),
            Bound("c", Valuations),
            Bound("B", Naturals),
            Bound("S", Bundles)));
    }

    private static Formula IndicatorValueFormula()
    {
        Formula bundle = F.Id("S");
        Formula target = F.Id("t");
        return Disp(ForAll(
            Relation(
                Apply(Call("indicatorValue", bundle), target),
                FormulaRelationOperator.Equal,
                Call("if", Relation(target, FormulaRelationOperator.MemberOf, bundle),
                    D(1), D(0))),
            Bound("T", F.Id("Type")),
            Bound("S", Bundles),
            Bound("t", Carrier)));
    }

    private static Formula MaximalFormula()
    {
        Formula feasible = F.Id("P");
        Formula bundle = F.Id("S");
        Formula maximal = Call("Maximal", feasible, bundle);
        return Disp(ForAll(
            And(
                Iff(maximal, UniqueBest(feasible, Call("indicatorValue", bundle), bundle)),
                Iff(maximal,
                    Exists(UniqueBest(feasible, F.Id("v"), bundle), Bound("v", Valuations)))),
            Bound("T", F.Id("Type")),
            Bound("P", Arrow(Bundles, F.Id("Prop"))),
            Bound("S", Bundles)));
    }

    private static Formula ExtensionFormula()
    {
        Formula bundle = F.Id("S");
        Formula maximal = F.Id("M");
        Formula extension = ForAll(
            Implies(
                Call("Affordable", F.Id("c"), F.Id("B"), bundle),
                Exists(
                    And(
                        Relation(bundle, FormulaRelationOperator.SubsetOf, maximal),
                        UniqueBest(AffordableFamily, F.Id("v"), maximal)),
                    Bound("v", Valuations),
                    Bound("M", Bundles))),
            Bound("S", Bundles));
        return Disp(ForAll(
            Iff(Call("Finite", FreeTargets), extension),
            Bound("T", F.Id("Type")),
            Bound("c", Valuations),
            Bound("B", Naturals)));
    }

    private static Formula ScarcePairFormula()
    {
        Formula cost = F.Id("c");
        Formula budget = F.Id("B");
        Formula first = F.Id("a");
        Formula second = F.Id("b");
        Formula bundle = F.Id("S");
        Formula pairCost = new Formula.Binary(
            Apply(cost, first), FormulaBinaryOperator.Add, Apply(cost, second));
        Formula scarce = Relation(budget, FormulaRelationOperator.LessThan, pairCost);
        Formula exclusion = ForAll(
            Implies(
                Call("Affordable", cost, budget, bundle),
                new Formula.Not(And(
                    Relation(first, FormulaRelationOperator.MemberOf, bundle),
                    Relation(second, FormulaRelationOperator.MemberOf, bundle)))),
            Bound("S", Bundles));
        Formula firstBundle = F.Id("SA");
        Formula secondBundle = F.Id("SB");
        Formula opposite = Exists(
            And(
                UniqueBest(AffordableFamily, F.Id("vA"), firstBundle),
                And(
                    UniqueBest(AffordableFamily, F.Id("vB"), secondBundle),
                    And(
                        Relation(first, FormulaRelationOperator.MemberOf, firstBundle),
                        And(
                            new Formula.Not(
                                Relation(second, FormulaRelationOperator.MemberOf, firstBundle)),
                            And(
                                Relation(second, FormulaRelationOperator.MemberOf, secondBundle),
                                new Formula.Not(Relation(
                                    first, FormulaRelationOperator.MemberOf, secondBundle))))))),
            Bound("vA", Valuations),
            Bound("vB", Valuations),
            Bound("SA", Bundles),
            Bound("SB", Bundles));
        Formula oppositeClause = Implies(
            Call("Finite", FreeTargets),
            Implies(
                Relation(Apply(cost, first), FormulaRelationOperator.LessThanOrEqual, budget),
                Implies(
                    Relation(Apply(cost, second), FormulaRelationOperator.LessThanOrEqual, budget),
                    Implies(scarce, opposite))));
        return Disp(ForAll(
            Implies(
                Relation(first, FormulaRelationOperator.NotEqual, second),
                And(Iff(scarce, exclusion), oppositeClause)),
            Bound("T", F.Id("Type")),
            Bound("c", Valuations),
            Bound("B", Naturals),
            Bound("a", Carrier),
            Bound("b", Carrier)));
    }

    private static Formula ResultFormula()
    {
        Formula cost = F.Id("c");
        Formula budget = F.Id("B");
        Formula bundle = F.Id("S");
        Formula panel = F.Id("W");
        Formula target = F.Id("t");
        Formula Maximal(Formula subject) => Call("Maximal", AffordableFamily, subject);
        Formula IndicatorBest(Formula subject) =>
            UniqueBest(AffordableFamily, Call("indicatorValue", subject), subject);
        Formula affordableAlone =
            Relation(Apply(cost, target), FormulaRelationOperator.LessThanOrEqual, budget);
        Formula selected = new Formula.SetBuilder(
            Exists(
                And(
                    Relation(F.Id("v"), FormulaRelationOperator.MemberOf, panel),
                    UniqueBest(AffordableFamily, F.Id("v"), bundle)),
                Bound("v", Valuations)),
            bundle,
            Bundles);
        Formula characterization = ForAll(Iff(Maximal(bundle), IndicatorBest(bundle)),
            Bound("S", Bundles));
        Formula selection = ForAll(
            And(
                Call("Finite", selected),
                Relation(Call("ncard", selected), FormulaRelationOperator.LessThanOrEqual,
                    Call("card", panel))),
            Bound("W", Call("Finset", Valuations)));
        Formula twoMaximal = Exists(
            And(
                Relation(F.Id("L"), FormulaRelationOperator.NotEqual, F.Id("R")),
                And(Maximal(F.Id("L")), Maximal(F.Id("R")))),
            Bound("L", Bundles),
            Bound("R", Bundles));
        Formula covering = Exists(
            And(
                Call("Affordable", cost, budget, bundle),
                ForAll(
                    Implies(affordableAlone,
                        Relation(target, FormulaRelationOperator.MemberOf, bundle)),
                    Bound("t", Carrier))),
            Bound("S", Bundles));
        Formula plurality = Iff(twoMaximal,
            And(Call("Finite", FreeTargets), new Formula.Not(covering)));
        Formula missed = new Formula.Bind(
            FormulaQuantifier.ForAll,
            FormulaIdentifier.Create("v"),
            panel,
            new Formula.Not(UniqueBest(AffordableFamily, F.Id("v"), bundle)));
        Formula escapes = ForAll(
            Exists(And(IndicatorBest(bundle), missed), Bound("S", Bundles)),
            Bound("W", Call("Finset", Valuations)));
        Formula unlisted = ForAll(
            Exists(
                And(
                    new Formula.Not(
                        Relation(target, FormulaRelationOperator.MemberOf, F.Id("L"))),
                    affordableAlone),
                Bound("t", Carrier)),
            Bound("L", Bundles));
        Formula escape = Iff(escapes, And(Call("Finite", FreeTargets), unlisted));
        return Disp(ForAll(
            And(characterization, And(selection, And(plurality, escape))),
            Bound("T", F.Id("Type")),
            Bound("c", Valuations),
            Bound("B", Naturals)));
    }
}
