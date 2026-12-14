using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.OpenIntegrableCircuit;

internal sealed class AdjacentExchangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When kappa is at most N, the open integrable circuit depths form an integer interval. A single exchange of adjacent opposite signs changes the depth by at most one, and every consecutive pair in the interval occurs across such an exchange.",
        H("Depth under adjacent sign exchanges"),
        Blocks(
            Paragraph(Text("Write D(N,S) for depth(N,circuit(N,S)), F for the finite subsets of the natural numbers, and I(a,b) for the inclusive interval of natural numbers from a to b. A placement is feasible when S is contained in I(1,N) and its cardinality is kappa. The sign at site j is determined by membership in S. Subtraction of natural numbers is truncated at zero.")),
            Node("AdjacentExchange", "Adjacent exchange", ExchangeFormula(),
                "The indices i and i+1 run over the actual sign positions. The signs there are opposite before the exchange. Their memberships are interchanged, and every other membership is preserved.", DescribeRole.Definition),
            Node("depth_adjacentExchange", "Unit variation", VariationFormula(),
                "In the new placement a constant interval contains at most one exchanged site. If it contains the left site, that site is its right endpoint. If it contains the right site, that site is its left endpoint. Trimming the endpoint leaves a constant interval in the old placement, possibly empty. The old run cap thus increases by at most one. Reverse the exchange for the second bound."),
            Node("exists_depth_iff", "Exact depth interval", RangeFormula(),
                "A feasible placement has at most N marked sites. For kappa at most N, the depth set is nonempty, its infimum is attained, and minDepth_all supplies the lower endpoint. Any constant interval injects into its sign fiber, giving the upper endpoint, which the placement I(1,kappa) attains. The consecutive-depth theorem supplies all values below that endpoint. For N=0 and kappa=0 the sole depth is one."),
            Node("exists_adjacentExchange_depth_succ", "When a consecutive depth pair occurs", CrossingFormula(),
                "A feasible source placement gives kappa at most N and bounds d below by the minimum. The grouped upper bound applied to the destination bounds d+1 above. Conversely, start at a minimizing placement and move marked sites left across unmarked neighbors. Each move decreases the sum of the marked positions by one. If there is no available leftward move, downward closure follows by induction on the sites, and the marked set is I(1,kappa) by its cardinality. The grouped depth is greater than d, so there is a first move from depth at most d to depth greater than d. The unit bounds force those two depths to be d and d+1."),
            Node("grouped_boundary_exchange", "Exact depths before and after the block boundary exchange", GroupedFormula(),
                "For positive block lengths, put S=I(1,kappa) and T=insert(kappa+1,I(1,kappa-1)). The two runs of the grouped placement have lengths kappa and N-kappa. After swapping the boundary, the outer runs have lengths kappa-1 and N-kappa-1, with two opposite singleton runs between them. In particular, A^m B^s becomes A^(m-1) B A B^(s-1). For majority length m at least two and minority length s positive, the depth drops from m+1 to m. The endpoint formulas apply in either order of the sign counts."),
            Node("exists_adjacentExchange_iff", "When an exchange exists", BoundaryFormula(false),
                "An exchange requires both sign fibers to be nonempty. When both are nonempty, the grouped placement has a boundary exchange. Empty and monochromatic chains have no exchange."),
            Node("exists_adjacentExchange_depth_ne_iff", "When a depth-changing exchange exists", BoundaryFormula(true),
                "At length two the mixed class has just depth two and admits a boundary exchange. In every longer mixed chain the grouped boundary exchange changes the depth by one.")),
        []));

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("openqc-exchange-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula N => F.Id("N");
    private static Formula K => F.Id("kappa");
    private static Formula S => F.Id("S");
    private static Formula T => F.Id("T");
    private static Formula Depth => F.Id("d");
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Sets => F.Id("F");
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula P(Formula a) => Seq(Open, a, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Iff, P(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula All(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), type, body);
    private static Formula Ex(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(v), type, body);
    private static Formula Cost(Formula a) => Call("D", N, a);
    private static Formula Exchange => Call("AdjacentExchange", N, S, T);
    private static Formula Minimum => Add(D(1), new Formula.Floor(new Formula.Fraction(N,
        Add(Call("min", K, Sub(N, K)), D(1)))));
    private static Formula Maximum => Add(D(1), Call("max", K, Sub(N, K)));
    private static Formula Mixed => And(Lt(D(0), K), Lt(K, N));
    private static Formula Positions(Formula placement) =>
        new Formula.Relation(placement, FormulaRelationOperator.SubsetOf, Call("I", D(1), N));
    private static Formula Count(Formula placement) => Equal(Call("card", placement), K);
    private static Formula Placement(Formula placement) => P(And(Positions(placement), Count(placement)));
    private static Formula Pair(Formula body) =>
        Ex("S", Sets, Ex("T", Sets, And(Placement(S), And(Placement(T), body))));

    private static Formula ExchangeFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j"), next = Add(i, D(1));
        Formula rest = All("j", Naturals(), Imp(And(Ne(j, i), Ne(j, next)), Iff(Member(j, T), Member(j, S))));
        return All("N", Naturals(), All("S", Sets, All("T", Sets, Iff(Exchange,
            Ex("i", Naturals(), And(Le(D(1), i), And(Lt(i, N),
                And(Iff(Member(i, S), new Formula.Not(P(Member(next, S)))),
                    And(Iff(Member(i, T), Member(next, S)),
                        And(Iff(Member(next, T), Member(i, S)), P(rest)))))))))));
    }

    private static Formula VariationFormula() =>
        All("N", Naturals(), All("S", Sets, All("T", Sets, Imp(Exchange,
            And(Le(Cost(T), Add(Cost(S), D(1))), Le(Cost(S), Add(Cost(T), D(1))))))));

    private static Formula RangeFormula() =>
        All("N", Naturals(), All("kappa", Naturals(), All("d", Naturals(), Iff(
            Ex("S", Sets, And(Placement(S), Equal(Cost(S), Depth))),
            And(Le(K, N), And(Le(Minimum, Depth), Le(Depth, Maximum)))))));

    private static Formula CrossingFormula() =>
        All("N", Naturals(), All("kappa", Naturals(), All("d", Naturals(),
            Iff(Pair(And(Exchange, And(Equal(Cost(S), Depth), Equal(Cost(T), Add(Depth, D(1)))))),
                And(Le(K, N), And(Le(Minimum, Depth), Lt(Depth, Maximum)))))));

    private static Formula GroupedFormula()
    {
        Formula newDepth = Add(D(1), Call("max", D(1), Call("max", Sub(K, D(1)), Sub(Sub(N, K), D(1)))));
        return All("N", Naturals(), All("kappa", Naturals(), Imp(Mixed,
            Pair(And(Equal(S, Call("I", D(1), K)),
                And(Equal(T, Call("insert", Add(K, D(1)), Call("I", D(1), Sub(K, D(1))))),
                    And(Exchange, And(Equal(Cost(S), Maximum), Equal(Cost(T), newDepth)))))))));
    }

    private static Formula BoundaryFormula(bool change) =>
        All("N", Naturals(), All("kappa", Naturals(), Iff(
            Pair(change ? And(Exchange, Ne(Cost(S), Cost(T))) : Exchange),
            change ? And(Mixed, Le(D(3), N)) : Mixed)));
}
