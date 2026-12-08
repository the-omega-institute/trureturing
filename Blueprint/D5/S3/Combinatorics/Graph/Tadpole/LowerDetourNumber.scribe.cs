using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class LowerDetourNumberDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula m = F.Id("m");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula Indices = Call("candidateIndices", m, n);
    private static readonly Formula Lower = Call("lowerNumber", m, n);
    private static readonly Formula RetainedOrders = Call("retainedCandidateOrders", m, n);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least order of an inclusion-maximal detour different-distance set in a tadpole.",
        H("The Lower Detour Different-Distance Number of Tadpoles"),
        Blocks(
            Paragraph(DefinitionDsl.Text(
                "Problem 4.3 (page 13) of Alsinai and Ahmed asks for the lower detour different-distance "
                + "number of tadpoles. The graph tadpole(m,n) attaches the n-edge path c₀,t₁,…,tₙ at c₀ "
                + "of the cycle Cₘ. Its vertex type Vertex(m,n) is the disjoint sum of Fin m and Fin n. "
                + "A tail label j represents height tailHeight(j) = j.val + 1.")),
            Definition("native-lower-number", "lowerNumber",
                ForTadpole(Equal(Lower, Call("sInf", Call("maximalOrders", m, n)))),
                "The infimum is taken in the natural numbers over the set of native maximal orders."),
            Definition("candidate-weight", "candidateWeight", CandidateWeight(),
                "The weight adds the cardinality of the cycle part to the length of the selected tail prefix."),
            Definition("candidate-extension-count", "candidateExtensionCount", ExtensionCount(),
                "The three factors test strictly larger weight, cycle inclusion, and tail inclusion. "
                + "Each qualifying index contributes one, including indices that realize the same superset."),
            Definition("retained-candidate-orders", "retainedCandidateOrders", RetainedOrdersDefinition(),
                "Filter candidateIndices by zero candidateExtensionCount and take the image under candidateWeight."),
            Theorem("lower-detour-number", "Least maximal order", "isLeast_maximalOrders_lowerNumber",
                InRange(Call("IsLeast", Call("maximalOrders", m, n), Lower)),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "The detourDistance is the greatest edge length of a native simple walk between "
                        + "the two endpoints. On the cycle it is zero on the diagonal and m − min(δ,m − δ) "
                        + "for distinct labels at absolute difference δ. The Lean names are cycleDistance(x,u) "
                        + "and cycleDepth(u) = cycleDistance(0,u). Two tail heights i and j have distance "
                        + "|i − j|, and cᵤ and tᵢ have distance cycleDepth(u) + i. A simple walk cannot make "
                        + "an excursion through the sole attachment and return. The longer cycle arc and "
                        + "the unique path segment attain "
                        + "the bounds, and for mixed endpoints the two pieces meet only at c₀.")),
                    Paragraph(DefinitionDsl.Text(
                        "IsDDD characterizes a detour different-distance set as a nonempty proper vertex finset "
                        + "such that each outside vertex has pairwise distinct distances to the selected "
                        + "vertices. Equivalently, every observer tying two distinct selected vertices "
                        + "belongs to the finset. The set maximalOrders(m,n) consists of the cardinalities "
                        + "of DDD sets S for which every DDD superset U of S is contained in S. "
                        + "The IsLeast statement gives an attaining set and a lower bound for every "
                        + "inclusion-maximal native DDD set.")))),
            Theorem("lower-number-minimum", "Minimum over candidates with zero strict extensions",
                "lowerNumber_eq_min", InRange(Equal(Lower, RetainedMinimum())),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "The family candidateIndices(m,n) consists of CandidateIndex records with fields "
                        + "cycle, start, and step. The cycle part C is "
                        + "a singleton, an opposite-parity pair on an even cycle, or a nonzero residue "
                        + "class r modulo an odd divisor q > 1 of m with m/q ≥ 3 and 1 ≤ r < q. "
                        + "For each C, take (a,s) = (0,1) for the empty tail or take 1 ≤ a ≤ n and "
                        + "1 ≤ s ≤ n with s odd. Cycle midpoint closure forces equal odd gaps for "
                        + "three or more selections. Equal attachment depths force selection of "
                        + "the entire tail. This excludes the full cycle by properness and excludes "
                        + "the residue classes through 0 by a mixed tie outside the class.")),
                    Paragraph(DefinitionDsl.Text(
                        "At height h, MixedTests requires cycleDistance(x,u) ≠ cycleDepth(x) + h for every "
                        + "selected cycle label u and every unselected cycle label x. When h exceeds "
                        + "cycleDepth(u) and has the same parity, the tail test requires h ≥ cycleDepth(u) + 2a "
                        + "and 2s to divide h − cycleDepth(u) − 2a. These conditions put the forced observer "
                        + "at an earlier term of the progression.")),
                    Paragraph(DefinitionDsl.Text(
                        "The tail of candidate(n,i) contains the first candidateLength(n,i) terms of the "
                        + "progression. candidateLength is zero for start zero. Otherwise it sums over "
                        + "0 ≤ j < heightBound(n,a,s) the product of the MixedTests indicators for "
                        + "0 ≤ k ≤ j at heights a + ks, using cycleDistance and cycleDepth. "
                        + "TailPrefix.longestPrefix_eq_sum_prod identifies this sum with the first failing "
                        + "index, or the bound when every term passes.")),
                    Paragraph(DefinitionDsl.Text(
                        "Every candidate is DDD. Every native DDD set with a nonempty cycle part is contained "
                        + "in the candidate with the same cycle part and tail parameters, using step 1 for a "
                        + "singleton tail. Every tail-only DDD set is contained in the full attached path "
                        + "including c₀, which is the candidate indexed by ({0},1,1).")),
                    Paragraph(DefinitionDsl.Text(
                        "TailIncluded(a,s,L,b,t,M) holds if L = 0. Otherwise it requires M > 0, b ≤ a, "
                        + "height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 "
                        + "or t dividing s.")),
                    Paragraph(DefinitionDsl.Text(
                        "An index with zero candidateExtensionCount realizes a maximal native DDD set. "
                        + "Any strict native DDD superset would be contained in a candidate of strictly "
                        + "larger weight. Conversely, "
                        + "any candidate containing a native maximal set equals that set and has zero strict "
                        + "candidate extensions. Finset.min′ uses the nonemptiness proved by "
                        + "retainedCandidateOrders_nonempty.")))),
            Theorem("retained-candidate-orders-nonempty", "Existence of a retained candidate order",
                "retainedCandidateOrders_nonempty", InRange(QualifiedCall("Finset", "Nonempty", RetainedOrders)),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "The least native maximal order belongs to retainedCandidateOrders(m,n).")))),
            Theorem("lower-number-indicator-sum", "Finite sum of zero indicators",
                "lowerNumber_eq_indicatorSum", InRange(Equal(Lower, IndicatorSum())),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For a natural number b, zeroIndicator(b) is Nat.div(1,1 + b), equal to 1 when "
                        + "b = 0 and to 0 otherwise. The inner sum counts indices with zero "
                        + "candidateExtensionCount and candidateWeight at most k. "
                        + "Several indices can represent the same candidate. Only positivity of the inner "
                        + "sum matters, and it holds exactly when some maximal order is at most k.")),
                    Paragraph(DefinitionDsl.Text(
                        "The full attached path including c₀ is maximal and has order n + 1. By the cycle "
                        + "classification, a strict DDD extension could only add one odd cycle label on "
                        + "an even cycle. If its shorter arc from c₀ has length r ≥ 3, the vertex at "
                        + "position (r + 1)/2 along that arc ties the added vertex and t₁. If r = 1, "
                        + "the vertex two steps from c₀ through the added vertex gives the tie. Both "
                        + "observers lie outside the proposed extension. Thus the outer sum counts all "
                        + "positive integers below the minimum, within the inclusive range 1 through n."))),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alsinai-ahmed-tadpole-lower-detour-number"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Owner + "isLeast_maximalOrders_lowerNumber"),
                     DeclarationHandle.Create(Owner + "lowerNumber_eq_min")])),
            Paragraph(DefinitionDsl.Text(
                "The tadpole(9,5) has lower detour different-distance number three by the minimum "
                + "formula, since the index ({3},4,1) realizes {c₃,t₄,t₅} with zero strict extensions "
                + "and every index of weight below three has a strict candidate extension.")))));

    private static DocumentBlock Theorem(string id, string title, string declaration,
        Formula statement, BlockSequence narrative, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            narrative, DescribeRole.Theorem, resolution);

    private static DocumentBlock Definition(string id, string declaration, Formula formula, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), DescribeRole.Definition);

    private static Formula InRange(Formula body) =>
        ForTadpole(Seq(Parenthesized(Seq(D(3), Sp, Leq, Sp, m, Sp, Land, Sp, D(1), Sp, Leq, Sp, n)),
            Sp, Implies, Sp, body));

    private static Formula ForTadpole(Formula body) => All(m, Nat, All(n, Nat, body));
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(variable, Colon, Sp, type)), Comma, Sp, body);
    private static Formula RetainedMinimum() =>
        Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id("min")), Apos, Parenthesized(RetainedOrders));

    private static Formula IndicatorSum()
    {
        var i = F.Id("i");
        var k = F.Id("k");
        var atMost = Seq(Weight(i), Sp, Leq, Sp, k);
        var count = Over(Sum, Member(i, Indices),
            Seq(Indicator(atMost), Sp, Cdot, Sp, Call("zeroIndicator", Extension(i))));
        var levels = QualifiedCall("Finset", "Icc", D(1), n);
        return Add(D(1), Over(Sum, Member(k, levels), Call("zeroIndicator", count)));
    }

    private static Formula CandidateWeight()
    {
        var i = F.Id("i");
        var cycleCard = QualifiedCall("Finset", "card", Cycle(i));
        return ForTadpole(All(i, Call("CandidateIndex", m), Equal(Weight(i), Add(cycleCard, Length(i)))));
    }

    private static Formula ExtensionCount()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var larger = Seq(Weight(i), Sp, Lt, Sp, Weight(j));
        var cycleIncluded = Seq(Cycle(i), Sp, Subseteq, Sp, Cycle(j));
        var tailIncluded = Call("TailIncluded",
            QualifiedCall("CandidateIndex", "start", i), QualifiedCall("CandidateIndex", "step", i), Length(i),
            QualifiedCall("CandidateIndex", "start", j), QualifiedCall("CandidateIndex", "step", j), Length(j));
        var term = Seq(Indicator(larger), Sp, Cdot, Sp, Indicator(cycleIncluded), Sp, Cdot, Sp,
            Indicator(tailIncluded));
        return ForTadpole(All(i, Call("CandidateIndex", m),
            Equal(Extension(i), Over(Sum, Member(j, Indices), term))));
    }

    private static Formula RetainedOrdersDefinition()
    {
        var i = F.Id("i");
        var zeroExtensions = Seq(i, Sp, Mapsto, Sp, Equal(Extension(i), D(0)));
        var filter = QualifiedCall("Finset", "filter", zeroExtensions, Indices);
        return ForTadpole(Equal(RetainedOrders,
            QualifiedCall("Finset", "image", Call("candidateWeight", n), filter)));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula QualifiedCall(string qualifier, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(qualifier), Dot, F.Id(name))), [.. args]);
    private static Formula Weight(Formula index) => Call("candidateWeight", n, index);
    private static Formula Extension(Formula index) => Call("candidateExtensionCount", n, index);
    private static Formula Length(Formula index) => Call("candidateLength", n, index);
    private static Formula Cycle(Formula index) => QualifiedCall("CandidateIndex", "cycle", index);
    private static Formula Indicator(Formula condition) => Call("ite", condition, D(1), D(0));
    private static Formula Over(Formula op, Formula index, Formula body) =>
        Seq(new Formula.Subscript(op, index), Sp, body);
    private static Formula Member(Formula element, Formula set) => Seq(element, Sp, InMacro, Sp, set);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
