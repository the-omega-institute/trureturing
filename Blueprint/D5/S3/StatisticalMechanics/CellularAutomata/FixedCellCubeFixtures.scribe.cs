using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class FixedCellCubeFixturesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite target-count counterexample and the field-recovery boundary of the eight-site cube.",
        H("Exact fixed-cell cube examples"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("h64-target-seven"),
                DeclarationHandle.Create(Gid + ".h64_target_seven"),
                H("Twelve feasible commands from code 64"),
                StatementSource.FromAuthor(Disp(TargetStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The packed cell code 64 is (0, 0, 1). Both boundary fields "
                    + "are zero and the second rewrite is zero. The function T returns the second "
                    + "current frame as a function of the first six-bit rewrite. Count(T,7) is the "
                    + "number of six-bit rewrites returning frame 7. Intent(T,7) is the existing "
                    + "minimum-Hamming-weight compiler on these inputs, which uses the smaller "
                    + "unsigned code to break a tie. Command zero reaches 7 at cost zero, whereas "
                    + "the vacuum command 42 reaches frame 4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("known-neighbors-causal"),
                DeclarationHandle.Create(Gid + ".known_neighbors_causal"),
                H("Known vacuum neighbors give causal field recovery"),
                StatementSource.FromAuthor(Disp(CausalStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A scenario specifies the initial complete cell and the "
                    + "command schedule at site zero. The other seven sites start at (0, 0, 42) "
                    + "and receive zero commands. A history assigns a frame to each natural-number "
                    + "tick. Visible and Field map a scenario to the current-frame history and the "
                    + "incoming-field history at site zero. The decoder simulates the other sites "
                    + "using their known inputs, feeding in the observed frame from site zero. "
                    + "Its field output at tick t uses the observed frames strictly before t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unknown-neighbor-nonrecovery"),
                DeclarationHandle.Create(Gid + ".unknown_neighbor_nonrecovery"),
                H("An unknown neighboring archive defeats two-frame prediction"),
                StatementSource.FromAuthor(Disp(NonrecoveryStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("W is the quiet cube and U differs only in site one's "
                    + "initial code, 2689 = (1, 0, 42). All commands are zero. The current "
                    + "frames agree initially at every site, and the full cell at site zero "
                    + "agrees at ticks zero and one. Step applies one synchronous tick, At "
                    + "reads a cell, and Read records the two observed frames at site zero. "
                    + "FieldOne and Next are the field at tick one and the visible frame at "
                    + "tick two there. The two worlds give the same pair (0, 0), but their "
                    + "fields and next frames are respectively 0 and 2. The frozen target "
                    + "recovery criterion excludes a decoder on the two-frame observation."))),
                DescribeRole.Theorem))));

    private static Formula TargetStatement() =>
        And(Eq(Call("Count", V("T"), D(7)), D(1, 2)),
            And(Eq(Call("Intent", V("T"), D(7)), Call("Some", D(0))),
                And(Eq(Call("T", D(0)), D(7)), Eq(Call("T", D(4, 2)), D(4)))));

    private static Formula CausalStatement()
    {
        Formula decoder = V("d"), first = V("f"), second = V("g"), tick = V("t"), earlier = V("s");
        var history = V("History");
        var agrees = All("s", V("Nat"), Imp(Lt(earlier, tick),
            Eq(Call("f", earlier), Call("g", earlier))));
        var sameField = Eq(Call("d", first, tick), Call("d", second, tick));
        var causal = All("f", history, All("g", history, All("t", V("Nat"), Imp(agrees, sameField))));
        return Bind(FormulaQuantifier.Exists, "d", Arrow(history, history),
            And(Eq(V("Field"), Call("Compose", decoder, V("Visible"))), causal));
    }

    private static Formula NonrecoveryStatement()
    {
        Formula quiet = V("W"), other = V("U"), site = V("i");
        var initial = All("i", V("Site"), Eq(Call("Current", Call("At", quiet, site)),
            Call("Current", Call("At", other, site))));
        Formula decoder = new Formula.Not(Bind(FormulaQuantifier.Exists, "d",
            Arrow(V("FramePair"), V("Frame")),
            Eq(V("Next"), Call("Compose", V("d"), V("Read")))));
        var facts = new Formula[]
        {
            initial,
            Eq(Call("At", quiet, D(0)), Call("At", other, D(0))),
            Eq(Call("At", Call("Step", quiet), D(0)), Call("At", Call("Step", other), D(0))),
            Eq(Call("Read", quiet), Call("Pair", D(0), D(0))),
            Eq(Call("Read", other), Call("Pair", D(0), D(0))),
            Eq(Call("FieldOne", quiet), D(0)),
            Eq(Call("FieldOne", other), D(2)),
            Eq(Call("Next", quiet), D(0)),
            Eq(Call("Next", other), D(2)),
        };
        for (int index = facts.Length - 1; index >= 0; --index)
        {
            decoder = And(facts[index], decoder);
        }
        return decoder;
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula Arrow(Formula domain, Formula output) => new Formula.TypeArrow(domain, output);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
