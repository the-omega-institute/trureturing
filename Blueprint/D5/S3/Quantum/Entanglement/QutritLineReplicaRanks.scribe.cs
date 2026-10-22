using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class QutritLineReplicaRanksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/QutritLineReplicaRanks.";
    private static Formula I(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) => new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Conj(params Formula[] f) => f.Aggregate(And);
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula Rank(int k, Formula c, string direction) =>
        Call("rank", Call("lineConstraint", Num(3), Num(3), Num(k), Num(0), c, Call(direction)));
    private static Formula Mat(Formula m, Formula n) => Call("Matrix", Fin(m), Fin(n), I("F"));

    private static Formula FactorRank() => All([
        B("F", Call("Field")), B("m", Call("Nat")), B("n", Call("Nat")), B("r", Call("Nat")),
        B("M", Mat(I("m"), I("n"))), B("c", Fun(Fin(I("r")), Fin(I("n")))),
        B("Q", Mat(I("r"), I("n"))), B("U", Mat(I("r"), I("m")))],
        Imp(And(Eqn(I("M"), Call("mul", Call("submatrix", I("M"), Call("identity"), I("c")), I("Q"))),
            Eqn(Call("mul", I("U"), Call("submatrix", I("M"), Call("identity"), I("c"))), Call("identityMatrix", I("r")))),
            Eqn(Call("rank", I("M")), I("r"))));

    private static Formula LineRanks() => Conj(
        Eqn(Rank(4, Call("identity"), "bellDirection"), Num(18)),
        All([B("i", Fin(Num(6)))], Eqn(Rank(3, Call("mergerAllocation", I("i")), "bellDirection"),
            Call("ite", Eqn(I("i"), Num(0)), Num(0), Num(6)))),
        All([B("i", Call("Cut4"))], Eqn(Rank(2, Call("cutAllocation", I("i")), "bellDirection"), Call("bellCutRank", I("i")))),
        Eqn(Rank(4, Call("identity"), "ghzDirection"), Num(26)),
        All([B("i", Fin(Num(6)))], Eqn(Rank(3, Call("mergerAllocation", I("i")), "ghzDirection"), Num(8))),
        All([B("i", Call("Cut4"))], Eqn(Rank(2, Call("cutAllocation", I("i")), "ghzDirection"), Num(2))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact translation-constraint ranks for actual qutrit Bell-product and GHZ amplitudes, with the complete source partition list.",
        H("Qutrit line replicas at all seven cuts"), Blocks(
            Item("Cut4", "The seven unordered cuts", Eqn(Call("Cut4"), Fin(Num(7))),
                "The four singleton cuts are followed by AB:CD, AC:BD and AD:BC. Each unordered cut is counted once.", DescribeRole.Definition),
            Item("cutAllocation", "The actual seven cut allocations", All([B("i", Call("Cut4"))], Eqn(Call("cutAllocation", I("i")), Call("cutRow", I("i")))),
                "cutRow has rows [0,1,1,1], [0,1,0,0], [0,0,1,0], [0,0,0,1], [0,0,1,1], [0,1,0,1], [0,1,1,0]. Each is a function from Fin(4) to Fin(2).", DescribeRole.Definition),
            Item("mergerAllocation", "The actual six merger allocations", All([B("i", Fin(Num(6)))], Eqn(Call("mergerAllocation", I("i")), Call("mergerRow", I("i")))),
                "mergerRow has rows [0,0,1,2], [0,1,0,2], [0,1,2,0], [0,1,1,2], [0,1,2,1], [0,1,2,2], for AB, AC, AD, BC, BD and CD respectively. Each maps Fin(4) to Fin(3).", DescribeRole.Definition),
            Item("bellDirection", "The Bell-product support direction", All([B("i", Fin(Num(4)))], Eqn(Call("bellDirection", I("i")), Call("bellDirectionEntry", I("i")))),
                "bellDirectionEntry has values [1,1,0,0] in ZMod(3).", DescribeRole.Definition),
            Item("ghzDirection", "The GHZ support direction", All([B("i", Fin(Num(4)))], Eqn(Call("ghzDirection", I("i")), Num(1))),
                "All four entries equal one in ZMod(3).", DescribeRole.Definition),
            Item("rank_from_columns", "A factorization and a left inverse determine rank", FactorRank(),
                "The two rank inequalities for a product give the upper and lower bounds. This is a consumed organization helper for the explicit algebraic identities, with arbitrary finite matrix dimensions and coefficient field.", DescribeRole.Theorem),
            Item("lineRanks", "The actual source constraint ranks", LineRanks(),
                "bellCutRank(i) has values [2,2,0,0,0,2,2]. Every displayed rank is the rank of lineConstraint over ZMod(3), with p=n=3 and reference vertex 0. Each k builds its own replica group. Explicit selected columns, a factorization and a left inverse are checked by kernel reduction and then connected entry by entry to that actual matrix. Zero matrices are proved directly. No numerical rank or assumed entropy table enters the proof. The full Bell and GHZ replica constraints have ranks 18 and 26; their actual amplitudes are linked by PrimeLineReplica in the consuming closed refutation.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
