using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundedDegree;

internal sealed class ParkingConditionedDominanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance";
    private const string Parking = "D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConjecture52";

    private static readonly Formula G = F.Id("G");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula V = F.Id("V");
    private static readonly Formula Vertex = F.Id("v");
    private static readonly Formula C = Sub(F.Id("C"), Vertex);
    private static readonly Formula Nat = F.Id("Nat");
    private static readonly Formula RankMonotone = Call("FirstChoiceRankMonotone", G);
    private static readonly Formula Next = Seq(K, Sp, Plus, Sp, D(1));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform static completion after a uniformly chosen first vertex connects conditional size means to the sequential parking comparison.",
        H("Conditional first-choice comparison in discrete parking"),
        Blocks(
            Theorem("jammedThrough_card_pos", "Every first vertex has a static completion",
                All("v", V, Lt(D(0), C)),
                "For every vertex v of a finite simple graph G, C_v counts maximal independent sets containing v. Extend the independent singleton {v} to a maximal independent set."),
            Paragraph(Text("On a nonempty finite simple graph, let M count all maximal independent sets. "
                + "For each maximal independent set I, firstChoiceWeight(G, I) is the sum of 1/C_v over the vertices v in I. "
                + "Choosing the first vertex uniformly and then completing uniformly gives I mass firstChoiceWeight(G, I) / card(V). "
                + "Dividing by the uniform mass 1/M gives the density (M / card(V)) × firstChoiceWeight(G, I). "
                + "Both denominators are positive. On the empty vertex type the first-choice law gives mass one to the empty configuration.")),
            Theorem("firstChoiceCDF_le_static", "First-choice dominance from conditional rank means",
                Implies(RankMonotone, All("k", Nat,
                    Le(Call("firstChoiceCDF", G, K), Call("static", G, K)))),
                "Assume the uniform mean of firstChoiceWeight within each attained size class of maximal independent sets is nondecreasing with size. The lower-tail comparison holds at every natural cutoff of a finite simple graph. Apply Mathlib's AntivaryOn.card_mul_sum_le_sum_mul_sum on the family of maximal independent sets to the conditional mean at each set's size and the lower-tail indicator at that size. Summing over size classes and using Finset.card_mul_expect recovers the original weights in the total and lower-tail sums. The total reciprocal-incidence weight is the vertex count. On the empty graph both CDFs equal one."),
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
                And(Implies(F.Id("True"), Compare(G, D(0))),
                    And(Implies(RankMonotone, Compare(G, D(1))),
                        All("k", Nat, Implies(And(RankMonotone,
                                All("v", V, Compare(Call("residualGraph", G, Vertex), Next))),
                            Compare(G, Seq(K, Sp, Plus, Sp, D(2))))))),
                "At cutoff zero the comparison holds unconditionally. A nonempty graph must choose a vertex, and the empty graph has both CDFs equal to one. At cutoff one, conditional rank-mean monotonicity suffices because the same unconditional cutoff-zero bound applies to every residual graph. For every natural k, cutoff k+2 requires conditional rank-mean monotonicity and the sequential-to-static comparison at k+1 in each residual graph. At positive cutoffs on a nonempty graph, average the residual bounds over the first vertex and apply the first-choice comparison.")),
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
