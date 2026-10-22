using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PrimeBipartiteReplicaContractionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/PrimeBipartiteReplicaContraction.";
    private static Formula I(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) => new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Nonzero(Formula a) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, Num(0));
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula G => Call("Replica", I("n"), I("k"));
    private static Formula Z => Call("ZMod", I("p"));
    private static Formula Vertices => Call("Sum", I("L"), I("R"));
    private static Formula Config => Fun(G, Fun(Vertices, Z));
    private static Formula Parameters(Formula f) => All([
        B("L", Call("FiniteType")), B("R", Call("FiniteType")), B("p", Call("Nat")),
        B("n", Call("Nat")), B("k", Call("Nat")), B("A", Call("Matrix", I("L"), I("R"), Z)),
        B("c", Fun(Vertices, Call("Fin", I("k"))))], f);
    private static Formula Rank => Call("rank", Call("replicaMatrix", I("n"), I("k"), I("A"), I("c")));
    private static Formula RankValue => Call("inv", Call("pow", Call("ofNatComplex", I("p")), Rank));

    private static Formula Bounds => And(Call("le", Num(2), I("n")), Call("le", Num(2), I("k")));
    private static Formula Entropy => Call("div", Call("mul", Call("ofNatReal", Rank), Call("log", Call("ofNatReal", I("p")))),
        Call("mul", Call("sub", Call("ofNatReal", I("n")), Num(1)), Call("pow", Call("ofNatReal", I("n")), Call("sub", I("k"), Num(2)))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Replica translations turn a weighted bipartite graph phase into an exact rectangular bilinear form over the prime field.",
        H("Bipartite replica contraction and matrix rank"), Blocks(
            Paragraph(Text("L and R are arbitrary finite sets. All allocations c into Fin(k) are permitted, including allocations with empty labelled parties. No assumption that p does not divide n is used. Each k uses the group Replica(n,k)=Fin(k-1) to ZMod(n). Matrix rank means the dimension of the range of the matrix multiplication linear map over ZMod(p).")),
            Item("splitReplicas", "Separating the two vertex classes", All([
                B("L", Call("FiniteType")), B("R", Call("FiniteType")), B("p", Call("Nat")),
                B("n", Call("Nat")), B("k", Call("Nat")), B("x", Config)],
                Eqn(Call("splitReplicas", I("x")), Call("pair", Call("leftFlatten", I("x")), Call("rightFlatten", I("x"))))),
                "leftFlatten(x)(u,r)=x(r)(inl(u)) and rightFlatten(x)(v,r)=x(r)(inr(v)). The inverse joins these two functions at every replica. This is an equivalence even when either vertex class is empty.", DescribeRole.Definition),
            Item("phase_sum_eq_matrix", "The exact replica phase", Parameters(Imp(Nonzero(I("n")),
                All([B("x", Config)], Eqn(Call("replicaPhaseSum", I("A"), I("c"), I("x")),
                    Call("dot", Call("leftFlatten", I("x")), Call("mulVec", Call("replicaMatrix", I("n"), I("k"), I("A"), I("c")), Call("rightFlatten", I("x")))))))),
                "replicaPhaseSum is the sum over r of phase(A,x(r)) minus phase(A,u maps to x(r+delta(c(u)))(u)). In the second term the left replica coordinate is translated back by delta(c(inl(u))). The remaining right displacement is delta(c(inr(v)))-delta(c(inl(u))), exactly the displacement in replicaMatrix.", DescribeRole.Theorem),
            Item("sourceZ_rank", "The source rank formula", Parameters(Imp(And(Call("Prime", I("p")), Nonzero(I("n"))),
                Eqn(Call("sourceZ", I("p"), I("n"), I("k"), I("c"), Call("graphState", I("A"))), RankValue))),
                "Character orthogonality sums out the left variables. The surviving right variables are the kernel of the rectangular multiplication map. Rank-nullity gives its cardinality, and normalization cancels the full configuration cardinality. The resulting inverse power includes p=2, divisibility p dividing n, zero weights and empty vertex classes.", DescribeRole.Theorem),
            Item("nativeZ_rank", "The native rank formula", Parameters(Imp(And(Call("Prime", I("p")), Nonzero(I("n"))),
                Eqn(Call("nativeZ", I("p"), I("n"), I("k"), I("c"), Call("graphState", I("A"))), RankValue))),
                "The native contraction is the conjugate of the source contraction. Its rank value is real, so conjugation preserves it.", DescribeRole.Theorem),
            Item("nativeZ_positive", "Positivity and reality", Parameters(Imp(And(Call("Prime", I("p")), Nonzero(I("n"))),
                And(Call("lt", Num(0), Call("re", Call("nativeZ", I("p"), I("n"), I("k"), I("c"), Call("graphState", I("A"))))),
                    Eqn(Call("im", Call("nativeZ", I("p"), I("n"), I("k"), I("c"), Call("graphState", I("A")))), Num(0))))),
                "The inverse prime power is strictly positive in the real numbers and has zero imaginary part.", DescribeRole.Theorem),
            Item("graphState_entropy", "The normalized replica entropy", Parameters(Imp(
                And(And(Call("Prime", I("p")), Nonzero(I("n"))), Bounds),
                Eqn(Call("SPrime", I("p"), I("n"), I("k"), I("c"), Call("graphState", I("A"))), Entropy))),
                "At index one the actual contraction is one by Hilbert normalization. For n and k at least two, n-1 and n^(k-2) are nonzero real denominators. Taking the real logarithm of the actual inverse prime power yields the stated entropy. An arbitrary coarsening is evaluated by composing its label-block map with the allocation and using its own value of k. Empty constituents and empty labelled blocks impose no additional hypothesis.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
