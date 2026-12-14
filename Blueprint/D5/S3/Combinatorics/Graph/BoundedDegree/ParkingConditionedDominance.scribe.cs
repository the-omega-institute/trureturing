using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundedDegree;

internal sealed class ParkingConditionedDominanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance";
    private const string Parking = "D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConjecture52";

    private static readonly Formula G = F.Id("G");
    private static readonly Formula I = F.Id("I");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula V = F.Id("V");
    private static readonly Formula Vertex = F.Id("v");
    private static readonly Formula M = F.Id("M");
    private static readonly Formula C = Sub(F.Id("C"), Vertex);
    private static readonly Formula J = F.Id("j");
    private static readonly Formula Nat = F.Id("Nat");
    private static readonly Formula RankMonotone = Call("FirstChoiceRankMonotone", G);
    private static readonly Formula Next = Seq(K, Sp, Plus, Sp, D(1));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform static completion after a uniformly chosen first vertex connects conditional size means to the sequential parking comparison.",
        H("Conditional first-choice comparison in discrete parking"),
        Blocks(
            Theorem("lowerTail_le_of_monotone_fiber_expect", "Conditional means and the lower tail",
                Implies(And(Lt(D(0), Call("W", F.Id("S"))),
                        Call("MonotoneOn", F.Id("mean"), F.Id("attained"))),
                    All("k", F.Id("R"), Le(Frac(Call("W", Call("L", K)), Call("W", F.Id("S"))),
                        Frac(Card(Call("L", K)), Card(F.Id("S")))))),
                "Let S be a finite family, let rank map its members to a linearly ordered type R, and take weights in a linearly ordered field. W(A) is the sum of weights on A and L(k) consists of members of S with rank at most k. Assume W(S) is positive and the uniform mean of the weight on each attained rank is nondecreasing on the set of attained ranks. The bound holds at every cutoff. Positive total weight implies S is nonempty. Nonnegative weights make the normalized sums probabilities."),
            Theorem("jammedThrough_card_pos", "Every first vertex has a static completion",
                All("v", V, Lt(D(0), C)),
                "For every vertex v of a finite simple graph G, C_v counts maximal independent sets containing v. Extend the independent singleton {v} to a maximal independent set."),
            Theorem("firstChoice_density", "Pointwise density of the first-choice law",
                Implies(And(Lt(D(0), Card(V)), Seq(I, Sp, InMacro, Sp, Call("jammedSets", G))),
                    Eqn(Frac(Call("firstChoiceMass", G, I), Frac(D(1), M)),
                        Seq(Frac(M, Card(V)), Sp, Call("firstChoiceWeight", G, I)))),
                "On a nonempty finite simple graph, M counts all maximal independent sets. Choose the first vertex uniformly, then choose uniformly among the maximal independent sets containing it. For each maximal independent set I, firstChoiceWeight is the sum of 1/C_v over vertices v in I. The ratio is relative to the uniform mass 1/M, with both denominators positive. On the empty vertex type the first-choice law gives mass one to the empty configuration."),
            Theorem("firstChoiceCDF_le_static", "First-choice dominance from conditional rank means",
                Implies(RankMonotone, All("k", Nat,
                    Le(Call("firstChoiceCDF", G, K), Call("static", G, K)))),
                "Assume the uniform mean of firstChoiceWeight within each attained size class of maximal independent sets is nondecreasing with size. The lower-tail comparison holds at every natural cutoff of a finite simple graph. The total reciprocal-incidence weight is the vertex count. On the empty graph both CDFs equal one."),
            Theorem("jammedThrough_eq_map", "Maximal independent sets after the first choice",
                All("v", V, Eqn(Call("jammedThrough", G, Vertex),
                    Call("map", Call("completeFirstChoice", G, Vertex),
                        Call("jammedSets", Call("residualGraph", G, Vertex))))),
                "For every vertex v of a finite simple graph, residualGraph is the induced graph on vertices outside the closed neighborhood of v. The embedding completeFirstChoice reinstates v. Its image on maximal independent sets is exactly the maximal independent sets of G containing v. The inverse removes v. Completion adds one to the set size, including when the residual graph is empty."),
            Theorem("firstChoiceCDF_succ", "First-choice CDF as an average over residual graphs",
                Implies(Lt(D(0), Card(V)), All("k", Nat,
                    Eqn(Call("firstChoiceCDF", G, Next), Frac(
                        Seq(Sub(Sum, Seq(Vertex, Sp, InMacro, Sp, V)), Sp,
                            Call("static", Call("residualGraph", G, Vertex), K)), Card(V))))),
                "For a nonempty finite simple graph and every natural k, condition on the chosen first vertex. Uniform static completion given v is carried by the insertion bijection from the residual static law. The shift in set size moves the residual cutoff from k+1 to k."),
            Theorem("seq_le_static_of_residual", "Sequential comparison by the first-step recurrence",
                Implies(And(RankMonotone, All("v", V, All("j", Nat,
                        Compare(Call("residualGraph", G, Vertex), J)))),
                    All("k", Nat, Compare(G, K))),
                "For a finite simple graph, assume conditional rank-mean monotonicity and the sequential-to-static lower-tail inequality at every natural cutoff in every graph obtained by deleting the closed neighborhood of a vertex. At positive cutoffs, apply the residual inequalities to the first-step average. At cutoff zero a nonempty graph must choose a vertex. The empty graph has both CDFs equal to one.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(Parking))]));

    private static DocumentBlock Theorem(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Sub(Formula value, Formula subscript) => new Formula.Subscript(value, subscript);
    private static Formula Card(Formula value) => Call("card", value);
    private static Formula Compare(Formula graph, Formula cutoff) =>
        Le(Call("seq", graph, cutoff, F.Id("univ")), Call("static", graph, cutoff));
    private static Formula All(string variable, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), type, body);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Frac(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Eqn(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
