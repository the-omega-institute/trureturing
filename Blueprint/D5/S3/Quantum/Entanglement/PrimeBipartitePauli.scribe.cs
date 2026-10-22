using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PrimeBipartitePauliDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/PrimeBipartitePauli.";
    private static Formula I(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) => new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Nonzero(Formula a) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, Num(0));
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula Z => Call("ZMod", I("p"));
    private static Formula X => Fun(I("V"), Z);
    private static Formula WeylArgs(Formula f) => All([
        B("V", Call("FiniteDecidableType")), B("p", Call("Nat")), B("t", Z),
        B("a", X), B("b", X)], Imp(Nonzero(I("p")), f));
    private static Formula GraphArgs(Formula f) => All([
        B("L", Call("FiniteDecidableType")), B("R", Call("FiniteDecidableType")),
        B("p", Call("Nat")), B("A", Call("Matrix", I("L"), I("R"), Z))], Imp(Nonzero(I("p")), f));

    private static Formula ReindexArgs(Formula f) => All([
        B("V", Call("FiniteDecidableType")), B("W", Call("FiniteDecidableType")), B("p", Call("Nat")),
        B("e", Call("Equivalence", I("V"), I("W"))), B("f", Fun(X, Call("Complex")))], Imp(Nonzero(I("p")), f));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted bipartite amplitudes span actual common positive eigenlines of tensor products of the native cyclic Weyl operators.",
        H("Native Pauli semantics for bipartite amplitudes"), Blocks(
            Item("pauliOp", "Tensor products of native Weyl operators", WeylArgs(All([B("x", X), B("y", X)],
                Eqn(Call("entry", Call("pauliOp", I("t"), I("a"), I("b")), I("x"), I("y")),
                    Call("tensorWeylEntry", I("p"), I("t"), I("a"), I("b"), I("x"), I("y"))))),
                "The entry is stdAddChar(t) times the product over u in V of (shiftMatrix(p)^val(a(u)) times clockMatrix(p)^val(b(u)))(x(u),y(u)). Both matrices are the native WindowRegister generators; the shift acts as X|x>=|x+1> and the clock uses the positive standard character.", DescribeRole.Definition),
            Item("IsPurePrimePauliStabilizer", "A unique common positive eigenline", All([
                B("V", Call("FiniteDecidableType")), B("p", Call("Nat")), B("f", Fun(X, Call("Complex")))],
                Imp(Nonzero(I("p")), Eqn(Call("IsPurePrimePauliStabilizer", I("p"), I("f")), Call("uniquePauliEigenline", I("p"), I("f"))))),
                "uniquePauliEigenline(p,f) asserts f is nonzero and that there exists a finite set S of triples (t,a,b) such that, for every amplitude g, all pauliOp(t,a,b) with (t,a,b) in S fix g if and only if g is a complex scalar multiple of f. No rank formula or entropy table occurs in this predicate.", DescribeRole.Definition),
            Item("pauliOp_action", "The exact computational-basis action", WeylArgs(All([
                B("f", Fun(X, Call("Complex"))), B("x", X)],
                Eqn(Call("apply", Call("mulVec", Call("pauliOp", I("t"), I("a"), I("b")), I("f")), I("x")),
                    Call("mul", Call("stdAddChar", Call("add", I("t"), Call("dot", I("b"), Call("sub", I("x"), I("a"))))),
                        Call("apply", I("f"), Call("sub", I("x"), I("a"))))))),
                "Multiplying the native matrices gives stdAddChar(t+b dot (x-a)) f(x-a). The exponent signs follow from the action of the native shift matrix, rather than from a convention assumed for an abstract Pauli label.", DescribeRole.Theorem),
            Item("phaseGradient", "The linear translation phase", GraphArgs(All([
                B("a", Fun(Call("Sum", I("L"), I("R")), Z))],
                Eqn(Call("phaseGradient", I("A"), I("a")), Call("bipartiteGradient", I("A"), I("a"))))),
                "At inl(u), the gradient is the sum over v of A(u,v)a(inr(v)); at inr(v), it is the sum over u of A(u,v)a(inl(u)).", DescribeRole.Definition),
            Item("graphState_pauli", "The graph-state common eigenline", GraphArgs(
                Call("IsPurePrimePauliStabilizer", I("p"), Call("graphState", I("A")))),
                "For every translation a, choose the actual Pauli triple (phase(A,a),a,phaseGradient(A,a)). The quadratic translation identity proves it fixes graphState(A). Conversely, applying a=x at configuration x forces every fixed amplitude f to satisfy f(x)=stdAddChar(phase(A,x)) f(0). The nonzero normalization scale then identifies the full common eigenspace with the scalar multiples of graphState(A). Empty vertex sets remain included.", DescribeRole.Theorem),
            Item("pauliOp_reindex_action", "Transporting native Pauli tensors", ReindexArgs(All([
                B("t", Z), B("a", X), B("b", X), B("x", Fun(I("W"), Z))], Eqn(
                    Call("apply", Call("mulVec", Call("pauliOp", I("t"), Call("compose", I("a"), Call("inverse", I("e"))), Call("compose", I("b"), Call("inverse", I("e")))), Call("reindexState", I("e"), I("f"))), I("x")),
                    Call("apply", Call("mulVec", Call("pauliOp", I("t"), I("a"), I("b")), I("f")), Call("compose", I("x"), I("e")))))),
                "The dot product is transported by the finite vertex equivalence. The positive clock phase and the shift both use the same inverse equivalence on labels.", DescribeRole.Theorem),
            Item("pauli_reindex", "Transporting the full common eigenline", ReindexArgs(Imp(
                Call("IsPurePrimePauliStabilizer", I("p"), I("f")),
                Call("IsPurePrimePauliStabilizer", I("p"), Call("reindexState", I("e"), I("f"))))),
                "Transport the complete finite Pauli witness set along the vertex equivalence. The inverse amplitude transport proves that the common eigenspace remains exactly one complex line.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
