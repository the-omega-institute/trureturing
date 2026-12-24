using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class JoinAdjacencyDimensionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");
    private static readonly Formula Graph = F.Id("H");
    private static readonly Formula Vertices = F.Id("V");
    private static readonly Formula GeneratorSet = F.Id("T");
    private static readonly Formula Join = Call("joinOne", Graph);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-set repairs for adjacency generators after adding a universal vertex.",
        H("Adjacency dimension under a single-vertex join"),
        Blocks(
            Definition("adjDistance", "adjacency-distance", "Adjacency distance",
                "Adjacency distance is zero for equal vertices, one for adjacent vertices, and two for distinct nonadjacent vertices."),
            Definition("distinguishers", "adjacency-distinguishers", "Distinguishers in a finite set",
                "Filter a finite set S to the vertices with different adjacency distances to x and y."),
            Definition("Generator", "adjacency-generator", "Adjacency generator",
                "A finite set S is a k-adjacency generator when each distinct pair has at least k distinguishers in S."),
            Definition("outside", "adjacency-outside-neighborhood", "Outside the open neighborhood",
                "The set Aₓ retains the members of S outside the open neighborhood of x. It contains x whenever x belongs to S."),
            Definition("joinOne", "adjacency-one-vertex-join", "Single-vertex join",
                "The old vertices are embedded by some and keep their edges. The new vertex none is adjacent to every old vertex."),
            Definition("adim", "adjacency-dimension-enat", "Adjacency dimension",
                "Take the extended-natural infimum of the cardinalities of all k-adjacency generators. It is attained whenever a generator exists and is infinity otherwise."),
            Result("mem_distinguishers_iff", "adjacency-neighborhood-distinguishers", "Neighborhood formula",
                "For distinct x and y, the distinguishers in S are its intersection with the union of {x,y} and the symmetric difference of the two open neighborhoods."),
            Result("generator_join_iff", "adjacency-generator-join-iff", "Generators containing the new vertex",
                "The lift of S together with the new vertex generates the join precisely when S generates H and |Aₓ| + 1 ≥ k for each old vertex x. The new vertex distinguishes every pair involving it and contributes zero to each old pair."),
            Result("adim_le_card", "adjacency-dimension-upper-bound", "Upper bound from a generator",
                "The dimension is at most the cardinality of each k-adjacency generator."),
            Result("adim_eq_card", "adjacency-dimension-from-minimum", "Dimension from a minimum",
                "A k-adjacency generator whose cardinality is at most that of every k-adjacency generator realizes the dimension."),
            Result("exists_basis", "adjacency-dimension-attained", "Attainment",
                "If a k-adjacency generator exists, some generator realizes the dimension."),
            Result("repair_four", "join-adjacency-four-repair", "Repair at k = 4",
                "For a 4-generator S of a finite simple graph H with feasible join, there is a 4-generator T of the join with |T| ≤ |S| + max(4, 1 + ⌊|S|/2⌋).",
                "Old-pair distinguishers lie in Aₓ ∪ Aᵧ. If two distinct vertices have |Aₓ| and |Aᵧ| at most two, their sets have size two and are disjoint. With at least two deficiencies, the disjoint sets pay for adding one old vertex per deficiency. A lone deficient vertex costs at most three old vertices. Then add the universal vertex."),
            Result("repair_five", "join-adjacency-five-repair", "Repair at k = 5",
                "For a 5-generator S of a finite simple graph H with feasible join, there is a 5-generator T of the join with 3|T| ≤ 4|S| + 12.",
                "An overlap between two size-three outside sets is a singleton at an endpoint in S, with the other endpoint outside S and nonadjacent. Adding the outside endpoint repairs both. Charge the pairwise disjoint size-three sets of the outside vertices and of the inside vertices without such a partner. At most one deficiency has size at most two, and a deficiency of size below two excludes all size-three deficiencies."),
            Result("adim_join_four_size", "join-adjacency-four-size", "Size bound at k = 4",
                "For finite H with feasible join, the dimensions of H and its join are attained natural numbers s and u with u ≤ s + max(4, 1 + ⌊s/2⌋)."),
            Result("adim_join_four_additive_of_card_le_eleven", "join-adjacency-through-eleven", "Additive four bound through order eleven",
                "For finite H of order at most eleven whose join has a 4-generator, the join dimension is at most the dimension of H plus four.",
                "The size bound suffices when s ≤ 7. When s ≥ 8, the entire join has at most twelve vertices and is a 4-generator by feasibility and monotonicity."),
            Describe.Lean(
                DescribeId.Create("join-adjacency-remark-seven-four-slopes"),
                DeclarationHandle.Create(Owner + "adim_join_scaled"),
                H("The two slope bounds in Remark 7.4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Vertices, Sp, Colon, Sp, F.Id("Type"), Close, Sp,
                    OpenBracket, Call("DecidableEq", Vertices), CloseBracket, Sp,
                    Open, Graph, Sp, Colon, Sp, Call("SimpleGraph", Vertices), Close, Sp,
                    OpenBracket, Call("DecidableRel", Call("Adj", Graph)), CloseBracket, Sp,
                    OpenBracket, Call("Finite", Vertices), CloseBracket, Comma, Sp,
                    Open, Feasible(4), Sp, Implies, Sp, Bound(4, 2, 3, D(4)), Close, Sp, Land, Sp,
                    Open, Feasible(5), Sp, Implies, Sp, Bound(5, 3, 4, D(1, 2)), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The bounds are in the extended naturals and each implication requires feasibility at its own multiplicity. Feasibility gives attained dimensions, so the constants in the source question can be taken as d₄ = 2 and d₅ = 4. The source assumes positive order and allows disconnected graphs. The bounds extend to empty H, where both H and its singleton join have dimension zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-remark-7-4-join-slopes"), ResolutionKind.Proved)),
            Result("generator_mono", "adjacency-generator-monotone", "Enlarging a generator",
                "Every finite superset of a k-adjacency generator is also a k-adjacency generator."),
            Result("join_distinguishers_new", "adjacency-join-apex-distinguishers", "Distinguishers from the apex",
                "Lift S into the join and include the apex. The distinguishers of the apex and the original vertex x are the apex and the vertices of S outside the open neighborhood of x.")),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Feasible(byte k) =>
        Seq(Open, Exists, Sp, GeneratorSet, Sp, Colon, Sp, Call("Finset", Call("Option", Vertices)),
            Comma, Sp, Call("Generator", Join, D(k), GeneratorSet), Close);

    private static Formula Bound(byte k, byte left, byte right, Formula constant) =>
        Seq(D(left), Sp, Cdot, Sp, Call("adim", Join, D(k)), Sp, Leq, Sp,
            D(right), Sp, Cdot, Sp, Call("adim", Graph, D(k)), Sp, Plus, Sp, constant);

    private static DocumentBlock Definition(string name, string id, string heading, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Result(string name, string id, string heading, string statement, string? proof = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            proof is null ? Blocks(Paragraph(Text(statement)))
                : Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
