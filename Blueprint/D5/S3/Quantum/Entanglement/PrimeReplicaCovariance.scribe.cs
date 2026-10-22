using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PrimeReplicaCovarianceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/PrimeReplicaCovariance.";
    private static Formula I(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) => new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Nonzero(Formula a) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, Num(0));
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula Z => Call("ZMod", I("p"));
    private static Formula Amp(Formula v) => Fun(Fun(v, Z), Call("Complex"));
    private static Formula ReindexArgs(Formula f) => All([
        B("V", Call("FiniteType")), B("W", Call("FiniteType")), B("p", Call("Nat")),
        B("n", Call("Nat")), B("k", Call("Nat")), B("e", Call("Equivalence", I("V"), I("W"))),
        B("c", Fun(I("W"), Call("Fin", I("k")))), B("f", Amp(I("V")))],
        Imp(And(Nonzero(I("p")), Nonzero(I("n"))), f));
    private static Formula ReindexEquation(string operation) => ReindexArgs(Eqn(
        Call(operation, I("p"), I("n"), I("k"), I("c"), Call("reindexState", I("e"), I("f"))),
        Call(operation, I("p"), I("n"), I("k"), Call("compose", I("c"), I("e")), I("f"))));
    private static Formula PartyEquation(string operation) => All([
        B("V", Call("FiniteType")), B("p", Call("Nat")), B("n", Call("Nat")), B("q", Call("Nat")),
        B("s", Call("Permutation", Call("Fin", Call("add", I("q"), Num(1))))),
        B("c", Fun(I("V"), Call("Fin", Call("add", I("q"), Num(1))))), B("f", Amp(I("V")))],
        Imp(And(Nonzero(I("p")), Nonzero(I("n"))), Eqn(
            Call(operation, I("p"), I("n"), Call("add", I("q"), Num(1)), Call("compose", I("s"), I("c")), I("f")),
            Call(operation, I("p"), I("n"), Call("add", I("q"), Num(1)), I("c"), I("f")))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual replica contractions respect computational-basis vertex equivalences and enumerations of labelled party blocks.",
        H("Replica covariance"), Blocks(
            Paragraph(Text("All vertex types are finite, including empty types. The modulus n need only be nonzero; the coordinate transformations use addition and negation and do not divide by n. ReindexState(e,f)(x) is f(x composed with e). A coarsening uses its block allocation at its own party count, so changing its block enumeration is a party permutation at that count.")),
            Item("reindexState", "Reindexing an actual amplitude", All([
                B("V", Call("Type")), B("W", Call("Type")), B("p", Call("Nat")),
                B("e", Call("Equivalence", I("V"), I("W"))), B("f", Amp(I("V"))), B("x", Fun(I("W"), Z))],
                Eqn(Call("apply", Call("reindexState", I("e"), I("f")), I("x")), Call("apply", I("f"), Call("compose", I("x"), I("e"))))),
                "This is the actual pullback on computational-basis inputs.", DescribeRole.Definition),
            Item("partyReplicaEquiv", "All party labels, including the reference label", All([
                B("n", Call("Nat")), B("q", Call("Nat")),
                B("s", Call("Permutation", Call("Fin", Call("add", I("q"), Num(1)))))],
                Eqn(Call("partyReplicaEquiv", I("n"), I("q"), I("s")), Call("zeroSumCoordinatePermutation", I("n"), I("q"), I("s")))),
                "Extend r:Fin(q) to ZMod(n) by the last coefficient minus the sum of all earlier coefficients. Permute the q+1 coefficients by the inverse party permutation, then discard the last coefficient. The zero-sum equation supplies the inverse.", DescribeRole.Definition),
            Item("nativeZ_reindex", "Native vertex covariance", ReindexEquation("nativeZ"),
                "The equivalence of replica configurations transports every local coordinate along e. Its inverse uses the inverse vertex equivalence.", DescribeRole.Theorem),
            Item("sourceZ_reindex", "Source vertex covariance", ReindexEquation("sourceZ"),
                "The same configuration equivalence transports the source conjugation convention.", DescribeRole.Theorem),
            Item("SPrime_reindex", "Entropy vertex covariance", ReindexEquation("SPrime"),
                "Both the actual contraction and its index-one normalization transport together.", DescribeRole.Theorem),
            Item("norm_reindex", "Hilbert norm covariance", All([
                B("V", Call("FiniteType")), B("W", Call("FiniteType")), B("p", Call("Nat")),
                B("e", Call("Equivalence", I("V"), I("W"))), B("f", Amp(I("V")))],
                Imp(Nonzero(I("p")), Eqn(Call("sumNormSq", Call("reindexState", I("e"), I("f"))), Call("sumNormSq", I("f"))))),
                "An equivalence of computational-basis inputs preserves the finite sum of squared amplitudes.", DescribeRole.Theorem),
            Item("nativeZ_party_permutation", "Changing the reference party", PartyEquation("nativeZ"),
                "Represent replica coordinates by q+1 coefficients whose sum is zero. Permuting those coefficients and dropping the last one is invertible. The displacement of label j becomes delta(s(j))-delta(s(last)). The common reference translation cancels by independently reindexing the two amplitude products.", DescribeRole.Theorem),
            Item("SPrime_party_permutation", "Block enumeration invariance", PartyEquation("SPrime"),
                "Both contraction indices obey the party permutation identity, so the actual normalized entropy is independent of the enumeration of the same blocks.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
