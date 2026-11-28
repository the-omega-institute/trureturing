using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class FiniteStateWorkCapacityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/merhav2026individualwork");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed finite-time engine falls short of capacity on every constant tape.",
        H("Work capacity and fixed finite-time information engines"),
        Blocks(
            Model("finite-time-stages", "finiteTimeStages", "Ordered finite-time stages",
                Equal(Call("finiteTimeStages", Memory, G, Tau),
                    Seq(OpenBracket, Call("lift", Call("ratchet", At(G, R), At(Tau, R)), At(Name("split"), R)),
                        Sp, Mid, Sp, R, Sp, InMacro, Sp, Call("Fin", L), CloseBracket)),
                "For a finite, decidable, nonempty alphabet A and block length m, each stage r has "
                + "a finite, decidable, nonempty memory S(r), a generator Gᵣ on blocks paired with "
                + "that memory, and a real time τᵣ ≥ 0. The list is in increasing stage order. "
                + "The split pairs the block and active memory and groups the inactive memories. "
                + "The lift leaves each inactive memory coordinate fixed."),
            Model("aligned-input-blocks", "alignedBlocks", "Aligned input blocks",
                Equal(Call("alignedBlocks", Tape, M, J),
                    Seq(OpenBracket, Open, CellIndex, Sp, Mapsto, Sp,
                        App(Tape, Seq(M, Sp, Cdot, Sp, BlockIndex, Sp, Plus, Sp, CellIndex)), Close,
                        Sp, Mid, Sp, BlockIndex, Sp, InMacro, Sp, Call("Fin", J), CloseBracket)),
                "Given a deterministic tape x from the naturals to A, the list contains the first "
                + "J blocks in increasing index i. Each block is a function of j in Fin m. "
                + "The formula uses the natural-number values of i and j."),
            Model("finite-time-engine", "Engine", "Finite-time engine and initialization",
                new Formula.Aligned([
                    Seq(L, Colon, Sp, Naturals, Comma, Quad, Sp, Memory, Colon, Sp, Call("Fin", L),
                        Sp, To, Sp, At(Name("Type"), F.Id("u"))),
                    Seq(At(G, R), Colon, Sp, Call("Generator", Seq(BlocksOfLength, Sp, Times, Sp, App(Memory, R))),
                        Comma, Quad, Sp, At(Tau, R), Colon, Sp, Reals, Comma, Quad, Sp, D(0), Sp, Le, Sp, At(Tau, R)),
                    Seq(Mu, Colon, Sp, Memories, Sp, To, Sp, Reals, Comma, Quad, Sp,
                        D(0), Sp, Le, Sp, App(Mu, State), Comma, Quad, Sp,
                        Equal(Seq(At(Sum, State), Sp, App(Mu, State)), D(1)))
                ]),
                "The alphabet is finite with decidable equality and the block length is m. The "
                + "stage count is L. Each memory S(r) is finite, has decidable equality and is "
                + "nonempty. Its universe is the same as the alphabet's. Times are nonnegative "
                + "at every stage. The joint law μ is nonnegative at every joint memory state u "
                + "and sums to one over all joint states."),
            Model("bounded-memory-engine-class", "EngineClass", "Engine class with bounded joint memory",
                Equal(Call("EngineClass", Alphabet, M, S),
                    Seq(OpenBrace, Engine, Colon, Sp, Call("Engine", Alphabet, M), Sp, Mid, Sp,
                        App(Name("Fintype", "card"), Seq(At(Prod, Seq(R, Colon, Sp, Call("Fin",
                            Member(Engine, "stageCount")))), Sp, App(Member(Engine, "memory"), R))),
                        Sp, Le, Sp, S, CloseBrace)),
                "This is the subtype of engines with joint memory cardinality at most s. "
                + "For the finite memories, the cardinality of the dependent product is the product of "
                + "the stage memory sizes."),
            Model("prefix-work-rate", "workRate", "Dimensionless mean work per input symbol",
                Equal(Call("workRate", Engine, Tape, J),
                    new Formula.Fraction(Call("meanWork",
                        Call("map", Name("Ratchet", "toCycle"),
                            Call("finiteTimeStages", Member(Engine, "memory"), Member(Engine, "generator"),
                                Member(Engine, "time"))),
                        Call("alignedBlocks", Tape, M, J), Seq(Open, CellIndex, Sp, Mapsto, Sp, F.Id("a"), Close),
                        Member(Engine, "initial")), Seq(M, Sp, Cdot, Sp, J))),
                "For a nonempty finite decidable alphabet, a is a chosen letter of A. The initial "
                + "block is the constant block a, which is overwritten by the first load. The stage "
                + "times come with the engine's nonnegativity proofs. The denominator uses the real "
                + "coercions of m and J. The source work rate uses positive aligned prefixes."),
            Describe.Lean(DescribeId.Create("class-capacity"),
                DeclarationHandle.Create(Module + ".classCapacity"),
                H("Capacity at a fixed resource pair"),
                StatementSource.FromAuthor(Disp(Equal(Call("classCapacity", Tape, M, S),
                    Liminf(J, Seq(At(Name("sup"), Seq(Engine, Colon, Sp, Call("EngineClass", Alphabet, M, S))),
                        Sp, Rate()))))), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "At block length m and memory budget s, each engine has finitely many stages and "
                    + "a product memory size at most s. For the first J aligned blocks, take the "
                    + "supremum of expected work in units of kT per input symbol over the entire "
                    + "class. Then take the liminf as J tends to infinity. The engine in the "
                    + "prefixwise supremum can depend on the tape and J."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("work-capacity"),
                DeclarationHandle.Create(Module + ".capacity"),
                H("Work capacity"),
                StatementSource.FromAuthor(Disp(Equal(Call("capacity", Tape),
                    Seq(At(Name("sup"), Seq(M, Comma, S, Colon, Sp, PositiveNaturals())),
                        Sp, Call("classCapacity", Tape, M, S))))), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Take the supremum of the fixed-resource capacities over all positive block "
                    + "lengths and memory budgets. Both suprema and the liminf are taken in the extended "
                    + "reals. This is Definition 1 with N equal to m times J."))), DescribeRole.Definition),
            Model("alphabet-attains-capacity", "AttainsCapacity", "Fixed-engine attainment for one alphabet",
                Equal(Call("AttainsCapacity", Alphabet), AttainmentBody()),
                "Fix a finite, decidable, nonempty alphabet A. Choose positive m and s and one engine "
                + "in that class before quantifying over deterministic tapes. The work-rate liminf "
                + "is taken in the extended reals."),
            Describe.Lean(DescribeId.Create("fixed-engine-universality-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("A single engine for every deterministic tape"),
                StatementSource.FromAuthor(Disp(ClaimBody())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "There exists a universe-zero finite alphabet of size at least two, a positive block length and "
                    + "memory budget, and one finite-time engine in that class whose work-rate liminf "
                    + "equals work capacity for every deterministic one-sided tape on the alphabet. "
                    + "The engine and its normalized joint initial memory law are fixed before the tape "
                    + "and prefix length."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-engine-work-rate-gap"),
                DeclarationHandle.Create(Module + ".finiteTime_workRate_limsup_lt"),
                H("A fixed finite-time engine has a strict work-rate gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take any positive block length and finite alphabet with at least two symbols. "
                    + "Each stage has its own nonempty finite memory, a finite Gibbs-balanced generator "
                    + "at fixed dimensionless energies, and a nonnegative interaction time. The row kernel "
                    + "is its matrix exponential and each stage preserves all inactive memory coordinates. "
                    + "The reversible half-time kernel gives a uniform full-time diagonal floor equal to "
                    + "the minimum normalized Gibbs probability of the stage. For any initial joint "
                    + "memory law and deterministic one-sided tape, the limsup of mean extracted work "
                    + "per symbol in units of kT is strictly below the log alphabet size. The strict "
                    + "ceiling depends on the engine."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("constant-tape-capacity"),
                DeclarationHandle.Create(Module + ".constant_capacity"),
                H("The constant tape has full work capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each letter of a finite alphabet of size q at least two, the constant tape has "
                    + "dimensionless work capacity log q. For fixed block length and memory budget, "
                    + "Definition 1 takes the liminf of the prefixwise supremum over finite-time engines. "
                    + "The outer supremum ranges over positive block lengths and memory budgets. The "
                    + "finite path bound limits the prefixwise supremum by log q plus log of the memory "
                    + "budget divided by the number of input symbols.")),
                    Paragraph(Text(
                    "The lower bound uses one stage with singleton memory. The reset generator to the "
                    + "normalized Gibbs law has a finite-time kernel that mixes the identity with a "
                    + "Gibbs draw. Assign energy zero to the constant block and energy m times c to every "
                    + "other block, where c lies strictly between zero and log q. For any finite reset "
                    + "time, the equilibrium mass of the constant block can be made smaller than "
                    + "the residual identity weight by increasing m. Since every segment starts at "
                    + "the same block, the exact normalized mean work is the energy per symbol times "
                    + "the finite-time probability of leaving that block. Varying c, time and block "
                    + "length makes these rates approach log q."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-engine-capacity-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("No fixed finite-time engine attains capacity on every tape"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, ClaimBody(), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "This is the negation of the Section 9 existential for finite alphabets of size at "
                    + "least two, positive segment lengths and positive memory budgets. On any constant "
                    + "tape, the fixed-engine liminf is at most its limsup, which is strictly below log q. "
                    + "That tape has capacity log q."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("merhav-2026-fixed-engine-capacity"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Model(string id, string handle, string title, Formula body, string scope) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + handle),
            H(title), StatementSource.FromAuthor(Disp(body)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(scope))), DescribeRole.Definition);

    private static readonly Formula Alphabet = F.Id("A");
    private static readonly Formula M = F.Id("m");
    private static readonly Formula S = F.Id("s");
    private static readonly Formula L = F.Id("L");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula J = F.Id("J");
    private static readonly Formula BlockIndex = F.Id("i");
    private static readonly Formula CellIndex = F.Id("j");
    private static readonly Formula State = F.Id("u");
    private static readonly Formula Memory = F.Id("S");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula Engine = F.Id("E");
    private static readonly Formula Tape = F.Id("x");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula BlocksOfLength = Seq(Open, Call("Fin", M), Sp, To, Sp, Alphabet, Close);
    private static readonly Formula Memories = Seq(At(Prod, Seq(R, Colon, Sp, Call("Fin", L))), Sp,
        App(Memory, R));

    private static Formula ClaimBody() => Seq(Exists, Sp, Alphabet, Colon, Name("Type"), Sp,
        OpenBracket, Call("Fintype", Alphabet), CloseBracket, Sp,
        OpenBracket, Call("DecidableEq", Alphabet), CloseBracket, Sp,
        OpenBracket, Call("Nonempty", Alphabet), CloseBracket, Comma, Sp,
        D(1), Lt, App(Name("Fintype", "card"), Alphabet), Sp, Land, Sp,
        Open, AttainmentBody(), Close);

    private static Formula AttainmentBody() =>
        Seq(Exists, Sp, M, Comma, S, Colon, PositiveNaturals(), Comma, Sp,
            Exists, Sp, Engine, Colon, Call("EngineClass", Alphabet, M, S), Comma, Sp,
            Forall, Sp, Tape, Colon, Naturals, Sp, To, Sp, Alphabet, Comma, Sp,
            Liminf(J, Rate()), Eq, Call("capacity", Tape));

    private static Formula PositiveNaturals() => Seq(OpenBrace, F.Id("n"), Colon, Naturals,
        Sp, Mid, Sp, D(0), Lt, F.Id("n"), CloseBrace);

    private static Formula Rate() =>
        Seq(Open, App(Name("E", "val", "workRate"), Tape, J), Colon, Name("EReal"), Close);

    private static Formula Liminf(Formula index, Formula body) =>
        App(Name("Filter", "liminf"), Seq(Open, index, Sp, Mapsto, Sp, body, Close), Name("Filter", "atTop"));

    private static Formula At(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Member(Formula owner, string field) => Seq(owner, Dot, Name(field));
    private static Formula Call(string name, params Formula[] args) => App(Name(name), args);
    private static Formula Equal(Formula lhs, Formula rhs) => Seq(lhs, Sp, Eq, Sp, rhs);

    private static Formula Name(params string[] parts)
    {
        var items = new System.Collections.Generic.List<Formula>();
        foreach (var part in parts)
        {
            if (items.Count > 0)
                items.Add(Dot);
            items.Add(F.Id(part));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }

    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
