using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class FiniteStateWorkPathBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/FiniteStateWorkPathBound";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/merhav2026individualwork");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Gibbs diagonal floor yields a strict coefficient in the finite cascade work bound.",
        H("Finite path bounds for information engines"),
        Blocks(
            Model("block-restriction", "blockRestriction", "Block restriction",
                Equal(Call("blockRestriction", K, B, U, V),
                    SumOver(C, Entry(K, Pair(B, U), Pair(C, V)))),
                "For a finite block type B and memory type R, fix the incoming block b. "
                + "Sum over the outgoing block c. The indices u and v are incoming and outgoing memory states."),
            Model("physical-cycle", "Cycle", "Physical cycle",
                Rows(Seq(K, Colon, Sp, RealMatrix(X), Comma, Sp, Energy, Colon, Sp, X, Sp, To, Sp, Reals),
                    Seq(D(0), Sp, Le, Sp, Entry(K, XState, Y), Comma, Quad, Sp,
                        Equal(SumOver(Y, Entry(K, XState, Y)), D(1)))),
                "The state type X is finite with decidable equality. A cycle has a nonnegative "
                + "row-stochastic kernel K and a real dimensionless energy e. The kernel conditions "
                + "hold for all states x and y."),
            Model("cycle-work", "work", "Endpoint work",
                Equal(Call("work", Cycle, XState, Y),
                    Seq(App(Field(Cycle, "energy"), Y), Sp, Minus, Sp, App(Field(Cycle, "energy"), XState))),
                "For a cycle C and states x and y, work is the endpoint energy increase in units of kT."),
            Model("physical-path", "Path", "Successor-state path",
                Rows(Equal(Call("Path", X, D(0)), Op("PUnit")),
                    Equal(Call("Path", X, Seq(N, Plus, D(1))), Seq(X, Sp, Times, Sp, Call("Path", X, N)))),
                "For any type X and natural number n, a path records the n successor states. "
                + "The empty path has the unit type in the same universe as X."),
            Model("finite-path-instance", "pathFintype", "Finite path instance",
                Rows(Seq(Call("pathFintype", N), Colon, Sp, Call("Fintype", Call("Path", X, N))),
                    Equal(Call("pathFintype", D(0)), Call("inferInstanceAs", Call("Fintype", Op("PUnit")))),
                    Equal(Call("pathFintype", Seq(N, Plus, D(1))),
                        Call("inferInstanceAs", Call("Fintype", Seq(X, Sp, Times, Sp, Call("Path", X, N)))))),
                "Given a finite X, use the unit instance at zero and the product instance at a successor, "
                + "with pathFintype n as the instance for the tail."),
            Model("conditional-path-probability", "pathProbability", "Conditional path probability",
                Rows(Equal(Call("pathProbability", EmptyList, XState, P), D(1)),
                    Equal(Call("pathProbability", Cons(Cycle, Cycles), XState, Pair(Y, P)),
                        Seq(Entry(Field(Cycle, "kernel"), XState, Y), Sp, Cdot, Sp,
                            Call("pathProbability", Cycles, Y, P)))),
                "For a list of physical cycles on finite X and starting state x, the path has one "
                + "successor per cycle. In the recursive clause y is the first successor and p is the tail."),
            Model("physical-path-work", "pathWork", "Path work",
                Rows(Equal(Call("pathWork", EmptyList, XState, P), D(0)),
                    Equal(Call("pathWork", Cons(Cycle, Cycles), XState, Pair(Y, P)),
                        Seq(Call("work", Cycle, XState, Y), Sp, Plus, Sp, Call("pathWork", Cycles, Y, P)))),
                "For the same cycle and path scope, add the work of the first transition to the tail work."),
            Model("loaded-tape-cycles", "tapeCycles", "Cycles of a loaded tape",
                Rows(Equal(Call("tapeCycles", Stages, EmptyList), EmptyList),
                    Equal(Call("tapeCycles", Stages, Cons(B, Tape)),
                        Seq(Bracket(Call("loadBlock", B)), Sp, Plus, Plus, Sp,
                            Stages, Sp, Plus, Plus, Sp, Call("tapeCycles", Stages, Tape))),
                    Seq(Equal(Entry(Sub(K, Op("load")), XState, Y),
                            new Formula.Subscript(D(1), Equal(Y, Pair(B, Sub(XState, D(2)))))),
                        Comma, Quad, Sp, Equal(App(Sub(Energy, Op("load")), XState), D(0)))),
                "For finite decidable block and memory types, each input block b inserts a deterministic "
                + "load before the list of stages. The load fixes the memory coordinate and has zero energy "
                + "at every state. The two plus signs denote list concatenation."),
            Model("tape-memory-transfer", "tapeTransfer", "Tape memory transfer",
                Rows(Equal(Entry(Sub(K, Pair(T, Cycle)), XState, Y),
                        Seq(Entry(Field(Cycle, "kernel"), XState, Y), Sp, Cdot, Sp,
                            App(Exp, Seq(T, Sp, Cdot, Sp, Call("work", Cycle, XState, Y))))),
                    Equal(Call("tapeTransfer", T, Stages, Tape),
                        Seq(Sub(Prod, Seq(B, Sp, InMacro, Sp, Tape)), Sp,
                            Call("blockRestriction", Seq(Sub(Prod, Seq(Cycle, Sp, InMacro, Sp, Stages)),
                                Sp, Sub(K, Pair(T, Cycle))), B)))),
                "The real tilt t is arbitrary. Both matrix products follow their list order and use "
                + "the identity for the empty list. The inner product runs over stages on block and "
                + "memory pairs. The outer product acts on memory alone."),
            Model("joint-tape-path-weight", "tapePathProbability", "Joint tape path weight",
                Equal(Call("tapePathProbability", Stages, Tape, InitialBlock, Mu, Pair(U, P)),
                    Seq(App(Mu, U), Sp, Cdot, Sp,
                        Call("pathProbability", Call("tapeCycles", Stages, Tape), Pair(InitialBlock, U), P))),
                "The path consists of the initial memory u and the successors p for the loaded cycle list. "
                + "The initial block is b₀. The definition accepts any real weights on memory."),
            Model("joint-tape-path-work", "tapePathWork", "Joint tape path work",
                Equal(Call("tapePathWork", Stages, Tape, InitialBlock, Pair(U, P)),
                    Call("pathWork", Call("tapeCycles", Stages, Tape), Pair(InitialBlock, U), P)),
                "The same joint path supplies the starting memory and the successors. Work is computed "
                + "on the full loaded cycle list."),
            Model("endpoint-ratchet", "Ratchet", "Endpoint ratchet",
                Rows(Balance(K),
                    Seq(D(0), Sp, Lt, Sp, DeltaLower, Sp, Le, Sp, Entry(K, XState, XState))),
                "A ratchet extends a physical cycle on finite decidable X by detailed balance at its "
                + "energy e and a real floor δ. The balance holds for all pairs of states and the floor "
                + "bound holds at each state."),
            Model("cascade-diagonal-floor", "cascadeFloor", "Cascade diagonal floor",
                Equal(Call("cascadeFloor", Stages),
                    Seq(Sub(Prod, Seq(Cycle, Sp, InMacro, Sp, Stages)), Sp, Field(Cycle, "floor"))),
                "The product is over the diagonal floors of the stages in a list of ratchets. "
                + "The empty cascade has floor one."),
            Model("mean-tape-work", "meanWork", "Weighted mean tape work",
                Equal(Call("meanWork", Stages, Tape, InitialBlock, Mu),
                    SumOver(Pair(U, P), Seq(
                        Call("tapePathProbability", Stages, Tape, InitialBlock, Mu, Pair(U, P)), Sp, Cdot, Sp,
                        Call("tapePathWork", Stages, Tape, InitialBlock, Pair(U, P))))),
                "Sum over all initial memories and paths of the loaded cycle list. The input weights "
                + "are arbitrary; the expression is an expectation when they form a probability law."),
            Model("half-time-ratchet", "ofHalfTime", "Ratchet from a reversible half-time cycle",
                Rows(Equal(Field(Call("ofHalfTime", Q), "kernel"), new Formula.Power(Field(Q, "kernel"), D(2))),
                    Equal(Field(Call("ofHalfTime", Q), "energy"), Field(Q, "energy")),
                    Equal(Field(Call("ofHalfTime", Q), "floor"),
                        Seq(Sub(Min, XState), Sp, Gibbs(Field(Q, "energy"))))),
                "The finite decidable state type is nonempty. The input cycle Q satisfies Gibbs detailed "
                + "balance with its endpoint energies. The minimum is over all states and the fraction "
                + "is the normalized Gibbs mass."),
            Model("lifted-ratchet", "lift", "Ratchet on active coordinates",
                Rows(Seq(Equal(Entry(Sub(K, Op("lift")), XState, Y),
                            Seq(Entry(K, Alpha, Beta), Sp, Cdot, Sp, Sub(D(1), Equal(Iota, Kappa)))),
                        Comma, Quad, Sp, Equal(App(Sub(Energy, Op("lift")), XState), App(Energy, Alpha))),
                    Equal(Sub(DeltaLower, Op("lift")), DeltaLower)),
                "Given a ratchet on X and a splitting equivalence from block and memory pairs to X × Y, "
                + "write the images of x and y as (α,ι) and (β,κ). All coordinate types are finite with "
                + "decidable equality. The lifted kernel uses the indicator of equal inactive coordinates."),
            Model("finite-gibbs-generator", "Generator", "Finite Gibbs-reversible generator",
                Rows(Seq(Q, Colon, Sp, RealMatrix(X), Comma, Quad, Sp, Energy, Colon, Sp, X, Sp, To, Sp, Reals),
                    Seq(XState, Sp, Neq, Sp, Y, Sp, Implies, Sp, D(0), Sp, Le, Sp, Entry(Q, XState, Y)),
                    Equal(SumOver(Y, Entry(Q, XState, Y)), D(0)), Balance(Q)),
                "The state type is finite with decidable equality. A generator has real rates Q "
                + "and dimensionless energy e. Its off-diagonal sign, zero row sums and detailed balance "
                + "hold for every relevant state or state pair."),
            Model("finite-time-cycle", "cycle", "Finite-time physical cycle",
                Rows(Equal(Field(Call("cycle", G, T), "kernel"),
                        App(Exp, Seq(T, Sp, Cdot, Sp, Field(G, "rates")))),
                    Equal(Field(Call("cycle", G, T), "energy"), Field(G, "energy"))),
                "For a generator G and a real time t with t ≥ 0, take the matrix exponential and "
                + "retain the generator energy. The resulting kernel is row stochastic."),
            Model("finite-time-ratchet", "ratchet", "Finite-time ratchet",
                Rows(Equal(Field(Call("ratchet", G, T), "kernel"),
                        App(Exp, Seq(T, Sp, Cdot, Sp, Field(G, "rates")))),
                    Equal(Field(Call("ratchet", G, T), "energy"), Field(G, "energy")),
                    Equal(Field(Call("ratchet", G, T), "floor"),
                        Seq(Sub(Min, XState), Sp, Gibbs(Field(G, "energy"))))),
                "The state type is finite, decidable and nonempty and the real time is nonnegative. "
                + "The reversible kernel at half the interaction time yields the floor in the "
                + "full-time ratchet. The minimum ranges over all states."),
            Describe.Lean(DescribeId.Create("excluded-diagonal-mass"),
                DeclarationHandle.Create(Module + ".blockRestriction_colSum_le"),
                H("Restricting the input block loses diagonal mass"),
                StatementSource.FromAuthor(Disp(Seq(
                    SumOver(U, SumOver(C, Entry(K, Pair(B, U), Pair(C, V)))), Sp, Le, Sp,
                    F.Id("M"), Sp, Minus, Sp, Seq(Open, F.Id("M"), Minus, D(1), Close), Sp, DeltaLower))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a finite column-stochastic matrix on block and memory pairs, fix the incoming "
                    + "block and the outgoing memory. The sum over the incoming memories and outgoing blocks "
                    + "is at most M minus (M minus one) times delta, where M is the number of blocks and "
                    + "delta is any real uniform lower bound on the diagonal. Each other block excludes "
                    + "its own diagonal entry from the associated column."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("segment-first-physical-path-sum"),
                DeclarationHandle.Create(Module + ".physical_pathSum"),
                H("The physical path sum contracts to memory transfers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a deterministic block list and any joint initial memory weights, the finite sum "
                    + "of the path probabilities times exp of the real tilt times the extracted work equals "
                    + "the initial row times the ordered product of block-restricted transfer matrices times "
                    + "the all-ones column. Each cycle contributes its endpoint energy increment in units "
                    + "of kT. The deterministic switch at the start of each segment loads the input block, "
                    + "retains memory and contributes zero work. This is the segment-first ordering of "
                    + "Merhav, arXiv:2611.33984v1, Section 3 and Appendix D."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("path-probability-mass"),
                DeclarationHandle.Create(Module + ".tapePathProbability_sum"),
                H("The finite path law preserves the initial mass"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Summing the probability products over the initial memory and all successive states "
                    + "gives the sum of the initial memory weights. The zero tilt reduces each cycle to "
                    + "its row-stochastic kernel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-mean-work-upper-bound"),
                DeclarationHandle.Create(Module + ".meanWork_le"),
                H("The finite mean-work bound has a strict per-block coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Fix any finite cascade of Gibbs-balanced endpoint kernels with strictly positive "
                    + "diagonal floors and a normalized joint initial memory law. With M greater than one "
                    + "blocks, S memory states and J input blocks, the mean extracted work in units of kT "
                    + "is at most log S plus J times log lambda. Here delta is the product of the stage "
                    + "floors and lambda equals M minus (M minus one) times delta, so one is at most lambda "
                    + "and lambda is strictly below M. The bound holds for every deterministic block list."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-memory-mean-work"),
                DeclarationHandle.Create(Module + ".oneStage_meanWork"),
                H("Repeating an input block with singleton memory"),
                StatementSource.FromAuthor(Disp(Equal(
                    Call("meanWork", Bracket(Cycle), Call("replicate", F.Id("J"), B), InitialBlock, Mu),
                    Seq(F.Id("J"), Sp, Cdot, Sp, SumOver(Y, Seq(
                        Entry(Field(Cycle, "kernel"), Pair(B, F.Id("r")), Y), Sp, Cdot, Sp,
                        Call("work", Cycle, Pair(B, F.Id("r")), Y))))))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take a single stage, a subsingleton memory type with a specified state r, and J "
                    + "repetitions of the same incoming block. The initial memory weights are real and "
                    + "their sum is one. The statement allows signed weights without a pointwise "
                    + "nonnegativity premise. Here normalization forces the sole state's weight to be one. "
                    + "The weighted mean work is J times the expected endpoint energy increment for that "
                    + "block. The deterministic load resets the incoming block at each "
                    + "segment, and the unique memory state carries no information between segments."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Model(string id, string handle, string title, Formula body, string scope) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + handle),
            H(title), StatementSource.FromAuthor(Disp(body)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(scope))), DescribeRole.Definition);

    private static readonly Formula K = F.Id("K");
    private static readonly Formula Q = F.Id("Q");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula B = F.Id("b");
    private static readonly Formula C = F.Id("c");
    private static readonly Formula U = F.Id("u");
    private static readonly Formula V = F.Id("v");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula XState = F.Id("x");
    private static readonly Formula Y = F.Id("y");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula T = F.Id("t");
    private static readonly Formula Energy = F.Id("e");
    private static readonly Formula Cycle = F.Id("C");
    private static readonly Formula Cycles = F.Id("cs");
    private static readonly Formula Stages = F.Id("stages");
    private static readonly Formula Tape = F.Id("tape");
    private static readonly Formula EmptyList = Seq(OpenBracket, CloseBracket);
    private static readonly Formula InitialBlock = Sub(B, D(0));
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Rows(params Formula[] rows) => new Formula.Aligned([.. rows]);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula App(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Op(name), args);
    private static Formula Field(Formula owner, string field) => Seq(owner, Dot, Op(field));
    private static Formula Equal(Formula lhs, Formula rhs) => Seq(lhs, Sp, Eq, Sp, rhs);
    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, Sp, second, Close);
    private static Formula Bracket(Formula value) => Seq(OpenBracket, value, CloseBracket);
    private static Formula Cons(Formula head, Formula tail) => Seq(head, Sp, Colon, Colon, Sp, tail);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula SumOver(Formula index, Formula term) => Seq(Sub(Sum, index), Sp, term);
    private static Formula Entry(Formula matrix, Formula from, Formula to) => App(matrix, from, to);
    private static Formula RealMatrix(Formula state) => Call("Matrix", state, state, Reals);
    private static Formula Gibbs(Formula energy) => new Formula.Fraction(
        App(Exp, Seq(Minus, App(energy, XState))),
        SumOver(Y, App(Exp, Seq(Minus, App(energy, Y)))));
    private static Formula Balance(Formula matrix) => Equal(
        Seq(Entry(matrix, XState, Y), Sp, Cdot, Sp, App(Exp, Seq(Minus, App(Energy, XState)))),
        Seq(Entry(matrix, Y, XState), Sp, Cdot, Sp, App(Exp, Seq(Minus, App(Energy, Y)))));
}
