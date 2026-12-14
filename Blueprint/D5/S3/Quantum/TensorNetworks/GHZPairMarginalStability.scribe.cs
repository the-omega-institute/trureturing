using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks;

internal sealed class GHZPairMarginalStabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least and greatest cut costs determine the full region of energy, leakage, and distance.",
        H("Weighted pair-marginal stability of the constant-word support"),
        Blocks(
            Paragraph(Text("For a chain of n qubits, Words denotes the computational words. "
                + "Densities denotes the positive matrices of trace one on those words. Weights assigns "
                + "a nonnegative real number to each unordered pair of distinct sites. The predicate "
                + "CutExtrema says that m and M bound the cut costs of all nonconstant words from below "
                + "and above, and that nonconstant words attain both costs.")),
            Paragraph(Text("Write E for the mean cut cost, q for the population outside the constant "
                + "words, and D for half the trace norm of the difference. InFace denotes support on "
                + "the constant words. ComponentSupport denotes support on words that are constant "
                + "along every positive-weight edge and hence throughout each positive-weight component.")),
            Item("disagreement_eq_pairMarginals", "Weighted disagreement is a cut expectation",
                Weighted(All("rho", Densities, EqOf(Energy(Id("rho")), Observed(Id("rho"))))),
                "PairSum is the sum over distinct pairs of their weights times the probability of "
                + "unequal bits in their two-site reductions. At n equal to two this uses the whole "
                + "system. The complement coordinates in each partial trace sum to the population "
                + "of all words with those retained bits. Exchanging the order of sums gives the "
                + "mean cut cost. The budget theorem uses this identity for both its hypothesis and witness."),
            Item("exists_cutExtrema", "Nontrivial cut extrema exist",
                Weighted(ImpliesIf(LessEq(D(2), Id("n")),
                    Some("m", Real, Some("M", Real, Extrema)))),
                "The word with a zero at site zero and a one elsewhere is nonconstant when at "
                + "least two sites are present. The two extrema are attained on this nonempty "
                + "finite set. Their costs may coincide."),
            Item("disagreement_eq_zero_iff", "Zero disagreement gives componentwise constant support",
                Weighted(All("rho", Densities, IffOf(EqOf(Energy(Id("rho")), D(0)),
                    Call("ComponentSupport", Id("w"), Id("rho"))))),
                "A word has zero cut cost exactly when it is constant on each connected component "
                + "of the positive-weight graph. Nonnegative summands force every other population "
                + "to vanish. Positivity forces its entire row and column to vanish."),
            Item("disagreement_bounds", "Energy bounds at fixed leakage",
                WithExtrema(All("rho", Densities, Between(
                    Product(Id("m"), Mass(Id("rho"))), Energy(Id("rho")), Product(Id("M"), Mass(Id("rho")))))),
                "Constant words have zero cut cost. Each other word has cut cost between the "
                + "minimum and maximum nontrivial cut costs. Multiply these bounds by the "
                + "word populations and sum."),
            Item("leakage_le_traceDistance", "Leakage is a lower bound on distance",
                All("n", Nat, All("rho", Densities, All("sigma", Densities,
                    ImpliesIf(Face(Id("sigma")), LessEq(Mass(Id("rho")), Distance(Id("rho"), Id("sigma"))))))),
                "The supported comparison contributes zero population on the excluded words. The "
                + "diagonal difference there is bounded by the diagonal of its positive part. "
                + "Its trace equals the trace distance because the full difference has trace zero."),
            Item("exists_supported_traceDistance_le", "Square root of leakage bounds the distance",
                All("n", Nat, All("rho", Densities, SupportedBound(Id("rho"), Root(Mass(Id("rho")))))),
                "For strictly interior leakage, project the purified state on the system support "
                + "and normalize by the square root of the retained mass. The two orthogonal components "
                + "give a pure-state difference of trace norm twice the square root of leakage. "
                + "Partial trace contracts this distance. At zero leakage the input is supported. "
                + "At unit leakage use any supported density and the general upper bound of one."),
            Item("exists_nearestDistance", "The support face admits a nearest density",
                All("n", Nat, All("rho", Densities, Some("d", Real, Minimum(Id("rho"), Id("d"))))),
                "The supported face is the compact physical fiber obtained by setting all excluded "
                + "rows to zero. It contains a constant-word basis density. The continuous trace "
                + "distance attains its minimum on this face."),
            Item("exact_joint_region", "Exact joint region of disagreement, leakage, and distance",
                WithExtrema(All("e", Real, All("q", Real, All("d", Real, JointRegion())))),
                "For positive leakage q, choose a unit vector outside the constant words with "
                + "cut expectation e/q by mixing the two cut extrema. When they coincide, take "
                + "one extremal word. Pair this vector with a constant word and form the density "
                + "block with diagonal entries 1 − q and q and coherence equal to the square root "
                + "of d squared minus q squared. Its determinant q − d squared is nonnegative. "
                + "Unit leakage forces d to equal one and the coherence to vanish. A positive "
                + "trace-preserving compression to the plane sends every supported comparison "
                + "to its constant basis state. At q equal to zero the only feasible triple is "
                + "the origin, attained by a constant word."),
            Item("sharp_budget", "Sharp leakage and trace-distance budgets",
                WithExtrema(All("epsilon", Real, ImpliesIf(LessEq(D(0), Id("epsilon")), Budget()))),
                "Let p equal one when m is zero, and the minimum of one and epsilon divided by "
                + "m when m is positive. Every input within the observed budget has leakage at "
                + "most p and admits a supported comparison at trace distance at most the square "
                + "root of p. At energy m times p the upper edge of the joint region gives one "
                + "density attaining both bounds. This includes zero budget with positive m, "
                + "which forces zero leakage, and zero minimum, which allows unit leakage."))));

    private static DocumentBlock Item(string name, string title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula Id(string name) => F.Id(name);
    private static Formula Nat => Id("Nat");
    private static Formula Real => Id("Real");
    private static Formula Densities => Call("Densities", Id("n"));
    private static Formula Extrema => Call("CutExtrema", Id("w"), Id("m"), Id("M"));
    private static Formula Weighted(Formula body) => All("n", Nat, All("w", Call("Weights", Id("n")), body));
    private static Formula WithExtrema(Formula body) => Weighted(All("m", Real, All("M", Real, ImpliesIf(Extrema, body))));
    private static Formula Energy(Formula state) => Call("E", Id("w"), state);
    private static Formula Observed(Formula state) => Call("PairSum", Id("w"), state);
    private static Formula Mass(Formula state) => Call("leakage", state);
    private static Formula Distance(Formula first, Formula second) => Call("D", first, second);
    private static Formula Face(Formula state) => Call("InFace", state);

    private static Formula SupportedBound(Formula state, Formula bound) =>
        Some("sigma", Densities, Both(Face(Id("sigma")), LessEq(Distance(state, Id("sigma")), bound)));

    private static Formula Minimum(Formula state, Formula distance) =>
        Some("sigma", Densities, Both(Face(Id("sigma")), EqOf(Distance(state, Id("sigma")), distance),
            All("tau", Densities, ImpliesIf(Face(Id("tau")), LessEq(distance, Distance(state, Id("tau")))))));

    private static Formula JointRegion()
    {
        var state = Id("rho");
        var energy = Id("e");
        var mass = Id("q");
        var distance = Id("d");
        return IffOf(
            Some("rho", Densities, Both(EqOf(Energy(state), energy), EqOf(Mass(state), mass), Minimum(state, distance))),
            Both(Between(D(0), mass, D(1)), Between(Product(Id("m"), mass), energy, Product(Id("M"), mass)),
                Between(mass, distance, Root(mass))));
    }

    private static Formula Budget()
    {
        var state = Id("rho");
        var budget = Id("epsilon");
        var bound = Call("p", Id("m"), budget);
        var withinBudget = LessEq(Observed(state), budget);
        return Both(
            All("rho", Densities, ImpliesIf(withinBudget,
                Both(LessEq(Mass(state), bound), SupportedBound(state, Root(bound))))),
            Some("rho", Densities, Both(withinBudget, EqOf(Mass(state), bound), Minimum(state, Root(bound)))));
    }

    private static Formula Call(string function, params Formula[] args) =>
        new Formula.Apply(Id(function), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula Root(Formula formula) => Seq(Sqrt, Grp(formula));
    private static Formula Product(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula EqOf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula LessEq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Between(Formula a, Formula b, Formula c) => Seq(a, Sp, Le, Sp, b, Sp, Le, Sp, c);
    private static Formula ImpliesIf(Formula premise, Formula body) =>
        new Formula.Logic(Par(premise), FormulaLogicOperator.Implies, Par(body));

    private static Formula IffOf(Formula first, Formula second) =>
        new Formula.Logic(Par(first), FormulaLogicOperator.Iff, Par(second));

    private static Formula Both(params Formula[] clauses) =>
        clauses.Aggregate((first, second) => new Formula.Logic(Par(first), FormulaLogicOperator.And, Par(second)));
}
