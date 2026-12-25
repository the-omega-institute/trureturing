using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class FixedCellCubeFixturesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Causal field reconstruction and archive-sensitive prediction on the eight-site cube.",
        H("Field reconstruction on the fixed-cell cube"),
        Blocks(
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
                H("A neighboring archive change reaches the second observed current"),
                StatementSource.FromAuthor(Disp(NonrecoveryStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start from an arbitrary cube W and replace only the "
                    + "archive of its x-neighbor at site one by a different frame a. Write U "
                    + "for the resulting cube. Both runs use the same first and second rewrite "
                    + "vectors c and d. At reads a complete cell, Past reads its archive, "
                    + "Current reads its current frame, and Step applies the given rewrite "
                    + "vector for one synchronous update. The initial current arrays agree. "
                    + "The archive difference first changes the neighbor's current. The "
                    + "mixer's x-coordinate swap is injective and the other two reads agree, "
                    + "so the second current at site zero differs even though its full cells "
                    + "agreed at ticks zero and one. The target recovery criterion then "
                    + "rules out recovering that current solely from those two local cells."))),
                DescribeRole.Theorem))));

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
        Formula world = V("W"), archive = V("a"), first = V("c"), second = V("d");
        Formula site = V("i"), zero = D(0);
        var other = Call("ReplaceArchive", world, archive);
        var firstWorld = Call("Step", world, first);
        var firstOther = Call("Step", other, first);
        var secondWorld = Call("Step", firstWorld, second);
        var secondOther = Call("Step", firstOther, second);
        var oldCurrents = All("i", V("Site"), Eq(Call("Current", Call("At", other, site)),
            Call("Current", Call("At", world, site))));
        var initial = Eq(Call("At", other, zero), Call("At", world, zero));
        var firstEqual = Eq(Call("At", firstOther, zero), Call("At", firstWorld, zero));
        var secondDistinct = Ne(Call("Current", Call("At", secondOther, zero)),
            Call("Current", Call("At", secondWorld, zero)));
        var changed = Ne(archive, Call("Past", Call("At", world, D(1))));
        var commands = Arrow(V("Site"), V("Control"));
        return All("W", V("Cube"), All("a", V("Frame"), All("c", commands, All("d", commands,
            Imp(changed, And(oldCurrents, And(initial, And(firstEqual, secondDistinct))))))));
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
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
