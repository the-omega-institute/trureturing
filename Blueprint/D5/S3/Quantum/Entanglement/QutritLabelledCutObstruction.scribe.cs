using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class QutritLabelledCutObstructionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.";
    private static Formula I(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) => new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Exists(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.Exists, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula Party => Call("Fin", Num(4));
    private static Formula Input => Fun(Party, Call("ZMod", Num(3)));
    private static Formula Amplitude => Fun(Input, Call("Complex"));
    private static Formula StateEquation(string state, Formula rhs) => All([B("x", Input)], Eqn(Call(state, I("x")), rhs));
    private static Formula Nonzero(Formula a) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, Num(0));
    private static Formula EntropyArgs(Formula body) => All([
        B("V", Call("FiniteType")), B("p", Call("Nat")), B("n", Call("Nat")),
        B("r", Fun(I("V"), Party)), B("f", Fun(Fun(I("V"), Call("ZMod", I("p"))), Call("Complex")))],
        Imp(And(Nonzero(I("p")), Nonzero(I("n"))), body));
    private static Formula Law => Exists([B("a", Call("Real")), B("c", Fun(Call("Fin", Num(7)), Call("Real")))],
        All([B("f", Amplitude)], Imp(And(Call("IsPurePrimePauliStabilizer", Num(3), I("f")),
            Eqn(Call("sumNormSq", I("f")), Num(1))), Eqn(Call("genuineEntropy", Num(3), Num(3), I("a"), Call("identity"), I("f")),
                Call("labelledCutCombination", I("c"), I("f"))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual four-qutrit amplitudes and the closed question of state-independent labelled-cut reduction.",
        H("Four-qutrit labelled cuts"), Blocks(
            Paragraph(Text("The four labels A,B,C,D are 0,1,2,3. Cut4 is Fin(7): A:BCD, B:ACD, C:ABD, D:ABC, AB:CD, AC:BD, AD:BC. Each unordered bipartition occurs once. The six three-party mergers are AB:C:D, AC:B:D, AD:B:C, BC:A:D, BD:A:C and CD:A:B, each once. Every constituent local space has dimension three.")),
            Paragraph(Text("The public cycle amplitude and failure of the proportional-I3 relation occur in Chang, Goswami, Iizuka and Miyata, arXiv:2608.29627v1, section 4.5, Table 7. The closed all-labelled-coefficient question below is a source-derived mathematical target, not a verbatim public conjecture or a priority claim. The amplitude and entropy definitions are independent of any reported rank table.")),
            Item("I3Prime", "Tripartite cut combination", EntropyArgs(Eqn(
                Call("I3Prime", I("p"), I("n"), I("r"), I("f")),
                Call("sub", Call("singletonCutSum", I("p"), I("n"), I("r"), I("f")), Call("pairedCutSum", I("p"), I("n"), I("r"), I("f"))))),
                "singletonCutSum is the sum of SPrime(p,n,2,cutAllocation(i) composed with r,f) for i=0,1,2,3. pairedCutSum uses i=4,5,6. Each unordered cut is counted once.", DescribeRole.Definition),
            Item("GM4Prime", "Arbitrary real genuine-entropy convention", EntropyArgs(All([B("a", Call("Real"))], Eqn(
                Call("GM4Prime", I("p"), I("n"), I("a"), I("r"), I("f")),
                Call("genuineEntropy", I("p"), I("n"), I("a"), I("r"), I("f"))))),
                "genuineEntropy(p,n,a,r,f) is SPrime(p,n,4,r,f) minus one third of the sum of SPrime(p,n,3,mergerAllocation(i) composed with r,f) over all six mergers, plus one third of singletonCutSum(p,n,r,f), minus a times I3Prime(p,n,r,f).", DescribeRole.Definition),
            Item("permuteState", "Actual party-permuted amplitudes", All([
                B("s", Call("Permutation", Party)), B("f", Amplitude), B("x", Input)], Eqn(
                    Call("permuteState", I("s"), I("f"), I("x")), Call("apply", I("f"), Call("compose", I("x"), I("s"))))),
                "Every permutation acts on the computational-basis amplitude with all four local dimensions fixed at three.", DescribeRole.Definition),
            Item("cycleState", "The actual cycle amplitude", StateEquation("cycleState",
                Call("mul", Call("div", Num(1), Num(9)), Call("stdAddChar", Call("cyclePhase", I("x"))))),
                "cyclePhase(x)=x(0)x(1)+x(0)x(2)+x(1)x(3)-x(2)x(3) in ZMod(3). Under the vertex equivalence with left labels A,D and right labels B,C, the rectangular edge matrix is [[1,1],[1,-1]].", DescribeRole.Definition),
            Item("bellState", "A Bell pair and two product factors", StateEquation("bellState",
                Call("ite", Call("bellSupport", I("x")), Call("ofReal", Call("inv", Call("sqrt", Num(3)))), Num(0))),
                "bellSupport(x) means x(0)=x(1), x(2)=0 and x(3)=0. This is the computational-basis Bell amplitude on AB with zero basis states on C and D.", DescribeRole.Definition),
            Item("ghzState", "The GHZ amplitude", StateEquation("ghzState",
                Call("ite", Call("ghzSupport", I("x")), Call("ofReal", Call("inv", Call("sqrt", Num(3)))), Num(0))),
                "ghzSupport(x) means x(0)=x(1)=x(2)=x(3). The support has exactly three configurations.", DescribeRole.Definition),
            Item("claim", "The closed universal reduction claim", Eqn(Call("claim"), Law),
                "genuineEntropy is GM4Prime: the four-party entropy minus one third of the sum over six mergers plus one third of the four singleton cuts, minus a times I3Prime. I3Prime is the singleton-cut sum minus the paired-cut sum. labelledCutCombination(c,f) sums c(cut) times the actual SPrime(3,3,2,cutAllocation(cut),f) over all seven cuts. The quantifier includes every actual normalized pure native qutrit Pauli stabilizer amplitude, with a and the coefficient vector fixed independently of the state. This definition asserts a proposition; it does not assert the proposition is true or false.", DescribeRole.Definition),
            Norm("bellState_normalized", "bellState"), Norm("ghzState_normalized", "ghzState"), Norm("cycleState_normalized", "cycleState"),
            Pauli("bellState_pauli", "bellState"), Pauli("ghzState_pauli", "ghzState"), Pauli("cycleState_pauli", "cycleState"),
            LineEntropy("bellState_entropy", "bellState", Call("bellDirection")),
            LineEntropy("ghzState_entropy", "ghzState", Call("ghzDirection")),
            Item("cycleState_entropy", "The actual full cycle entropy",
                Eqn(Call("SPrime", Num(3), Num(3), Num(4), Call("identity"), Call("cycleState")),
                    Call("mul", Call("div", Num(20), Num(9)), Call("log", Num(3)))),
                "The full rectangular translation matrix has size 54 by 54. Its rank is proved to be 40 by an explicit factorization and left inverse over ZMod(3), with an equality to the actual replicaMatrix. Rank-nullity for that same matrix gives kernel dimension 14, so its entropy uses rank 54-14=40 and equals 20 log(3)/9. The nullity application is internal to this entropy proof. Both algebraic identities are checked by kernel reduction, without a rank premise or a native decision axiom.", DescribeRole.Theorem),
            Item("cycleState_entropies", "Every individual source coarsening of the cycle", And(
                Eqn(Call("SPrime", Num(3), Num(3), Num(4), Call("identity"), Call("cycleState")),
                    Call("mul", Call("div", Num(20), Num(9)), Call("log", Num(3)))),
                And(All([B("i", Call("Fin", Num(6)))], Eqn(
                    Call("SPrime", Num(3), Num(3), Num(3), Call("mergerAllocation", I("i")), Call("cycleState")),
                    Call("mul", Num(2), Call("log", Num(3))))),
                    And(All([B("i", Call("Fin", Num(4)))], Eqn(
                        Call("SPrime", Num(3), Num(3), Num(2), Call("cutAllocation", Call("singletonCut", I("i"))), Call("cycleState")), Call("log", Num(3)))),
                        All([B("i", Call("Fin", Num(3)))], Eqn(
                            Call("SPrime", Num(3), Num(3), Num(2), Call("cutAllocation", Call("pairedCut", I("i"))), Call("cycleState")),
                            Call("mul", Num(2), Call("log", Num(3)))))))),
                "singletonCut(i) is the inclusion of 0,1,2,3 into Fin(7); pairedCut(i) has value 4+i. All six merger ranks are 12; all four singleton ranks are 2; all three paired ranks are 4. The checked algebraic factorizations are connected to each actual source allocation and its own replica group. Each distinct unordered cut or merger is counted once.", DescribeRole.Theorem),
            ActualTables("bellState_entropies", "bellState", Num(1),
                Call("ite", Eqn(I("i"), Num(0)), Num(0), Num(1)), Call("bellCutEntropy", I("i"))),
            ActualTables("ghzState_entropies", "ghzState", Call("div", Num(13), Num(9)),
                Call("div", Num(4), Num(3)), Num(1)),
            Item("result", "Every real convention and every labelled cut vector fail", new Formula.Not(I("claim")),
                "The proof averages the hypothesized equality over all 24 party permutations of each actual normalized Pauli witness. A proved bijection enumerates S4; explicit partition transports preserve every merger and unordered cut. Each singleton cut occurs six times and each paired cut eight times, so averaging replaces arbitrary labelled coefficients by one coefficient alpha on the four singleton cuts and one beta on the three paired cuts. Bell and GHZ force the excluded combination, while the actual cycle supplies a nonzero multiple of log(3). The convention term cancels for every real a, and log(3) is proved nonzero. All permutation images remain actual normalized qutrit stabilizers by the native tensor-Pauli transport theorem. This is a literal negation of the single closed claim, with no rank or entropy table hypothesis.", DescribeRole.Theorem))));

    private static DocumentBlock ActualTables(string name, string state, Formula full, Formula merger, Formula cut) =>
        Item(name, "Every actual source coarsening", And(
            Eqn(Call("SPrime", Num(3), Num(3), Num(4), Call("identity"), Call(state)), Call("mul", full, Call("log", Num(3)))),
            And(All([B("i", Call("Fin", Num(6)))], Eqn(
                    Call("SPrime", Num(3), Num(3), Num(3), Call("mergerAllocation", I("i")), Call(state)), Call("mul", merger, Call("log", Num(3))))),
                All([B("i", Call("Cut4"))], Eqn(
                    Call("SPrime", Num(3), Num(3), Num(2), Call("cutAllocation", I("i")), Call(state)), Call("mul", cut, Call("log", Num(3))))))),
            "bellCutEntropy(i) has values [1,1,0,0,0,1,1], in the seven-cut source order. Each value follows from the actual support translation matrix and its checked rank. Bell's AB merger has zero entropy and the other five have entropy log(3). GHZ has entropy 13 log(3)/9 at four parties, 4 log(3)/3 at each merger and log(3) at each cut.", DescribeRole.Theorem);

    private static DocumentBlock LineEntropy(string name, string state, Formula direction) => Item(name,
        "Actual support translation rank", All([
            B("n", Call("Nat")), B("k", Call("Nat")), B("c", Fun(Party, Call("Fin", I("k"))))], Imp(
                And(Nonzero(I("n")), And(Call("le", Num(2), I("n")), Call("le", Num(2), I("k")))), Eqn(
                    Call("SPrime", Num(3), I("n"), I("k"), I("c"), Call(state)),
                    Call("div", Call("mul", Call("ofNatReal", Call("rank", Call("lineConstraint", I("k"), Num(0), I("c"), direction))), Call("log", Num(3))),
                        Call("mul", Call("sub", Call("ofNatReal", I("n")), Num(1)),
                            Call("pow", Call("ofNatReal", I("n")), Call("sub", I("k"), Num(2)))))))),
        "bellDirection is [1,1,0,0] and ghzDirection is [1,1,1,1] over ZMod(3). The actual amplitude is identified with lineState at reference vertex 0. The rank concerns its explicit support translation matrix, rather than a value assumed for the entropy.", DescribeRole.Theorem);

    private static DocumentBlock Norm(string name, string state) => Item(name, "Unit Hilbert norm",
        Eqn(Call("sumNormSq", Call(state)), Num(1)),
        "The sum runs over every four-qutrit computational-basis configuration. The sparse witnesses use an explicit three-element support equivalence; the cycle uses the proved bipartite amplitude normalization.", DescribeRole.Theorem);
    private static DocumentBlock Pauli(string name, string state) => Item(name, "An actual native Pauli eigenline",
        Call("IsPurePrimePauliStabilizer", Num(3), Call(state)),
        "The stabilizer predicate is the unique common positive eigenline of a finite set of actual tensor products of the native qutrit shift and clock operators, with central phases. It contains no entropy table or rank assumption.", DescribeRole.Theorem);
    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
