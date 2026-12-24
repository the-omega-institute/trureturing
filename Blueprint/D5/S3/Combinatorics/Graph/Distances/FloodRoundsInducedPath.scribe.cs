using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class FloodRoundsInducedPathDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rounds of a flood fill count distance from the seed, and the slowest floods of a graph are its longest induced paths.",
        H("Flood-fill rounds and longest induced paths"),
        Blocks(
            Paragraph(Text(
                "Let G be a simple graph on a vertex set V. Call the vertices in a set O open and start a wave from the open vertices of a seed set S. "
                + "In each round the wave spreads to all open neighbours. How many rounds change the wave, "
                + "and how large can this number be when O and S vary? "
                + "Neither the graph nor the sets have to be finite. The set of open vertices need not be connected.")),
            Define("flood-step", "floodStep", "One round",
                Seq(F.Id("F"), Open, w, Close, Eq, OpenBrace, v, InMacro, Sp, O, Mid, Sp, v, InMacro, Sp, w, Sp, Lor, Sp,
                    Exists, Sp, u, InMacro, Sp, w, Comma, Sp, u, Sim, Sp, v, CloseBrace),
                "The symbol u ~ v means that u and v are adjacent in G. The new wave consists of the open vertices that lie in w or have a neighbour in w."),
            Define("flood-wave", "flood", "The wave",
                Seq(Wave(D(0)), Eq, OpenBrace, v, InMacro, Sp, O, Mid, Sp, v, InMacro, Sp, S, CloseBrace, Comma, Quad, Sp,
                    Wave(Seq(t, Plus, D(1))), Eq, F.Id("F"), Open, Wave(t), Close),
                "The set W_t is the wave after t rounds. Seed vertices outside O are deleted before the first round."),
            Define("flood-rounds", "floodRounds", "The number of changing rounds",
                Seq(R(O, S), Eq, Lvert, OpenBrace, t, InMacro, Sp, Nat, Mid, Sp, Wave(Seq(t, Plus, D(1))), Neq, Sp, Wave(t), CloseBrace, Rvert),
                "The value is a natural number or infinity. The index t stands for round t + 1."),
            Define("flood-seed-distance", "seedDist", "Distance from the open seed",
                Seq(Dist(v), Eq, Operatorname, Grp(F.Id("inf")), Underscore, Grp(s, InMacro, Sp, O, Comma, Sp, s, InMacro, Sp, S), Sp,
                    Operatorname, Grp(F.Id("dist")), Underscore, Grp(F.Id("G"), OpenBracket, O, CloseBracket), Open, s, Comma, v, Close),
                "Here v is a vertex of O and the distance is measured in the subgraph induced on O, so only routes through open vertices count. "
                + "It is infinite when no open seed vertex can be reached from v."),
            Describe.Lean(
                DescribeId.Create("flood-rounds-distance"),
                DeclarationHandle.Create(Prefix + "flood_rounds_eq_largest_distance"),
                H("The changing rounds are the first R rounds, and R is the largest finite distance"),
                StatementSource.FromAuthor(DistanceStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The statement holds for all sets O and S of vertices. The first line says that exactly the rounds 1, ..., R(O,S) change the wave. "
                        + "In the second line the supremum is taken in the natural numbers with infinity. It is 0 when no vertex of O has finite distance, "
                        + "which happens exactly when O contains no vertex of S. "
                        + "The third line says exactly when the supremum is attained: O must contain a vertex of S, and the number of changing rounds must be finite. "
                        + "The last line says that it is finite whenever O is finite.")),
                    Paragraph(Text(
                        "By induction on t, the wave W_t is the set of open vertices at distance at most t from the open seed. "
                        + "So round t + 1 changes the wave exactly when some vertex has distance t + 1. "
                        + "A vertex at finite distance n + 1 has an open neighbour at distance n, hence the indices of the changing rounds form an initial segment "
                        + "of the natural numbers, and an initial segment is determined by its size.")),
                    Paragraph(Text(
                        "What the third line needs is a finite number of rounds, not a finite set O. If O is infinite and any two distinct vertices of O are adjacent, "
                        + "a single seed vertex in O gives R(O,S) = 1, and every other vertex of O is at distance 1. If O is an infinite path seeded at its first vertex, every round "
                        + "changes the wave, so R(O,S) is infinite, while every distance is finite."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "An induced path with k edges is a sequence of k + 1 distinct vertices in which two vertices are adjacent exactly when they are consecutive. "
                + "In other words, it is an embedding f of the path graph on the vertices 0, ..., k into G as an induced subgraph. "
                + "Below, Path_{k+1} is this path graph and Emb(Path_{k+1}, G) is the set of these embeddings, written pathGraph (k + 1) ↪g G in Lean. "
                + "P(S) is the set of the numbers k for which G has an induced path f(0), ..., f(k) with f(0) in S and with f(1), ..., f(k) outside S. "
                + "P is the set of the numbers k for which G has an induced path with k edges.")),
            Describe.Lean(
                DescribeId.Create("flood-rounds-longest-induced-path"),
                DeclarationHandle.Create(Prefix + "max_flood_rounds_eq_longest_induced_path"),
                H("The largest number of rounds is the length of a longest induced path"),
                StatementSource.FromAuthor(PathStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a natural number m and a set A, the equation m = max A means that m belongs to A and that every element of A is at most m. "
                        + "In particular, a set of round numbers with such a maximum does not contain infinity. "
                        + "The first clause describes all finite round numbers for a fixed seed set, not only the largest one. "
                        + "The second clause says that the largest number of rounds and the length of a longest path from S are the same number, and that one exists exactly when the other does. "
                        + "The third clause lets the seed vary, over all sets and over single vertices. "
                        + "The last clause says that the maxima exist in a finite graph.")),
                    Paragraph(Text(
                        "Suppose that R(O,S) = k with k at least 1. Then some vertex of O has distance k from the open seed. Stepping back one unit of distance at a time gives vertices f(0), ..., f(k) with f(i) at distance i "
                        + "and with consecutive vertices adjacent. Distances of adjacent open vertices differ by at most 1, so there are no other edges among the f(i). "
                        + "The vertices of S in O are those at distance 0, so only f(0) lies in S. For k = 0 a single vertex of S is such a path.")),
                    Paragraph(Text(
                        "Conversely, let O consist of the vertices of such a path. The open seed is f(0) alone, and after t rounds the wave is f(0), ..., f(t), up to the end of the path. "
                        + "Exactly k rounds change it. "
                        + "If R(O,S) is infinite, there are vertices at every distance, so there are induced paths of every length and neither side has a maximum. "
                        + "This gives the second clause. For the third, the start of any induced path can serve as a one-vertex seed. "
                        + "In a finite graph the number of vertices bounds the length of induced paths, so the maxima exist.")),
                    Paragraph(Text(
                        "The vertex set need not be finite for the maxima to agree. In an infinite graph in which any two distinct vertices are adjacent, every longest induced path has one edge, "
                        + "and one round is the maximum for a one-vertex seed. The seed set in the first two clauses must be nonempty. For the empty seed there are 0 changing rounds, but there is no path that starts in S. "
                        + "The vertex set in the third clause must be nonempty for the same reason. "
                        + "If S is the whole vertex set, only k = 0 occurs, although G may have long induced paths. So the condition that the path avoids S after its start cannot be dropped."))),
                DescribeRole.Theorem))));

    private static readonly Formula w = F.Id("w"), v = F.Id("v"), u = F.Id("u"), s = F.Id("s"), t = F.Id("t"), k = F.Id("k"), m = F.Id("m"),
        f = F.Id("f"), i = F.Id("i"), O = F.Id("O"), S = F.Id("S"), V = F.Id("V"), P = F.Id("P");

    private static Formula SeedSets => Seq(Forall, Sp, S, Subseteq, Sp, V, Comma, Sp, S, Neq, Sp, Varnothing);
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Wave(Formula index) => Seq(F.Id("W"), Underscore, Grp(index));
    private static Formula R(Formula open, Formula seed) => Seq(F.Id("R"), Open, open, Comma, seed, Close);
    private static Formula Dist(Formula x) => Seq(F.Id("d"), Open, x, Close);
    private static Formula Braces(params Formula[] items) => Seq([OpenBrace, .. items, CloseBrace]);
    private static Formula PathGraph => Seq(Operatorname, Grp(F.Id("Path")), Underscore, Grp(k, Plus, D(1)));
    private static Formula Embedding => Seq(f, InMacro, Sp, Operatorname, Grp(F.Id("Emb")), Open, PathGraph, Comma, F.Id("G"), Close);

    private static DocumentBlock Define(string id, string declaration, string title, Formula formula, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static Formula DistanceStatement() => Disp(new Formula.Aligned([
        Seq(Amp, Forall, Sp, t, InMacro, Sp, Nat, Comma, Quad, Sp, Wave(Seq(t, Plus, D(1))), Neq, Sp, Wave(t), Sp, Iff, Sp, t, Lt, R(O, S), Comma),
        Seq(Amp, R(O, S), Eq, Operatorname, Grp(F.Id("sup")), Underscore, Grp(v, InMacro, Sp, O, Comma, Sp, Dist(v), Neq, Sp, Infty), Sp, Dist(v), Comma),
        Seq(Amp, Open, Exists, Sp, v, InMacro, Sp, O, Comma, Sp, Dist(v), Neq, Sp, Infty, Sp, Land, Sp, Dist(v), Eq, R(O, S), Close, Sp, Iff, Sp,
            Open, Exists, Sp, s, InMacro, Sp, S, Comma, Sp, s, InMacro, Sp, O, Close, Sp, Land, Sp, R(O, S), Neq, Sp, Infty, Comma),
        Seq(Amp, Lvert, Sp, O, Rvert, Lt, Infty, Sp, Implies, Sp, R(O, S), Neq, Sp, Infty),
    ]));

    private static Formula PathStatement() => Disp(new Formula.Aligned([
        Seq(Amp, SeedSets, Comma, Sp, Forall, Sp, k, InMacro, Sp, Nat, Comma),
        Seq(Amp, Quad, Sp, Open, Exists, Sp, O, Subseteq, Sp, V, Comma, Sp, R(O, S), Eq, k, Close, Sp, Iff, Sp, k, InMacro, Sp, P, Open, S, Close, Comma),
        Seq(Amp, SeedSets, Comma, Sp, Forall, Sp, m, InMacro, Sp, Nat, Comma),
        Seq(Amp, Quad, Sp, m, Eq, Max, Braces(R(O, S), Mid, Sp, O, Subseteq, Sp, V), Sp, Iff, Sp, m, Eq, Max, Sp, P, Open, S, Close, Comma),
        Seq(Amp, V, Neq, Sp, Varnothing, Sp, Implies, Sp, Forall, Sp, m, InMacro, Sp, Nat, Comma),
        Seq(Amp, Quad, Sp, Open, m, Eq, Max, Braces(R(O, S), Mid, Sp, O, Comma, S, Subseteq, Sp, V), Sp, Iff, Sp, m, Eq, Max, Sp, P, Close),
        Seq(Amp, Quad, Sp, Land, Sp, Open, m, Eq, Max, Braces(R(O, Braces(s)), Mid, Sp, O, Subseteq, Sp, V, Comma, Sp, s, InMacro, Sp, V),
            Sp, Iff, Sp, m, Eq, Max, Sp, P, Close, Comma),
        Seq(Amp, Lvert, Sp, V, Rvert, Lt, Infty, Sp, Implies, Sp, Open, SeedSets, Comma, Sp,
            Exists, Sp, m, InMacro, Sp, Nat, Comma, Sp, m, Eq, Max, Sp, P, Open, S, Close, Close),
        Seq(Amp, Quad, Sp, Land, Sp, Open, V, Neq, Sp, Varnothing, Sp, Implies, Sp,
            Exists, Sp, m, InMacro, Sp, Nat, Comma, Sp, m, Eq, Max, Sp, P, Close, Comma),
        Seq(Amp, P, Open, S, Close, Eq, Braces(k, Mid, Sp, Exists, Sp, Embedding, Comma, Sp, f, Open, D(0), Close, InMacro, Sp, S, Sp, Land, Sp,
            Forall, Sp, i, Neq, Sp, D(0), Comma, Sp, f, Open, i, Close, InMacro, Sp, V, Setminus, Sp, S), Comma),
        Seq(Amp, P, Eq, Braces(k, Mid, Sp, Exists, Sp, Embedding)),
    ]));
}
