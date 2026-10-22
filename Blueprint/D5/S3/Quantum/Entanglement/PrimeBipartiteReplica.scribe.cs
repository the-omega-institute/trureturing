using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PrimeBipartiteReplicaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/PrimeBipartiteReplica.";
    private static Formula Id(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] a) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(s), [.. a]);
    private static Formula.BoundVariable B(string s, Formula t) => new(FormulaIdentifier.Create(s), t);
    private static Formula All(Formula.BoundVariable[] b, Formula f) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], f);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Nat => Call("Nat");
    private static Formula C => Call("Complex");
    private static Formula Z => Call("ZMod", Id("p"));
    private static Formula Vertices => Call("Sum", Id("L"), Id("R"));
    private static Formula Nonzero(Formula a) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, Num(0));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Fun(Formula a, Formula b) => Call("Function", a, b);
    private static Formula Graph(Formula body) => All([
        B("L", Call("FiniteType")), B("R", Call("FiniteType")), B("p", Nat),
        B("A", Call("Matrix", Id("L"), Id("R"), Z))], Imp(Nonzero(Id("p")), body));
    private static Formula ReplicaArgs(Formula body) => All([
        B("V", Call("FiniteType")), B("p", Nat), B("n", Nat), B("k", Nat),
        B("c", Fun(Id("V"), Call("Fin", Id("k")))), B("f", Fun(Fun(Id("V"), Z), C))],
        Imp(new Formula.Logic(Nonzero(Id("p")), FormulaLogicOperator.And, Nonzero(Id("n"))), body));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted bipartite phases, normalized computational-basis amplitudes and finite replica contractions.",
        H("Prime bipartite replica amplitudes"), Blocks(
            Paragraph(Text("L and R are arbitrary finite types, including empty types. Scalars p and n are nonzero natural moduli wherever standard characters or finite replica sums occur. No condition relating p and n is imposed. Sum denotes the disjoint union, card the finite cardinality, star complex conjugation, and sumNormSq(f) the sum of squared absolute values over every input of f.")),
            Item("phase", "The bipartite phase", Graph(All([B("x", Fun(Vertices, Z))],
                Eqn(Call("phase", Id("A"), Id("x")), Call("sumEdges", Id("A"), Id("x"))))),
                "sumEdges(A,x) means the sum over u in L and v in R of A(u,v)x(inl(u))x(inr(v)). Every weight is retained, including zero weights. There is no factor one half.", DescribeRole.Definition),
            Item("amplitudeScale", "Normalization by the full dimension", All([
                B("p", Nat), B("V", Call("FiniteType"))], Eqn(Call("amplitudeScale", Id("p"), Id("V")),
                    Call("ofReal", Call("inv", Call("sqrt", Call("pow", Call("ofNat", Id("p")), Call("card", Id("V")))))))),
                "The square root is taken in the real numbers before its reciprocal is embedded in the complex numbers. The exponent is card(V), with no integer division.", DescribeRole.Definition),
            Item("graphState", "The graph amplitude", Graph(All([B("x", Fun(Vertices, Z))],
                Eqn(Call("graphState", Id("A"), Id("x")), Call("mul", Call("amplitudeScale", Id("p"), Vertices),
                    Call("stdAddChar", Call("phase", Id("A"), Id("x"))))))),
                "The standard positive character is exp(2 pi i t/p). This is the actual computational-basis amplitude on every configuration.", DescribeRole.Definition),
            Item("Replica", "Replica labels", All([B("n", Nat), B("k", Nat)],
                Eqn(Call("Replica", Id("n"), Id("k")), Fun(Call("Fin", Call("sub", Id("k"), Num(1))), Call("ZMod", Id("n"))))),
                "Each party count k has its own replica group, of cardinality n to the power k minus one.", DescribeRole.Definition),
            Item("delta", "Party translations", All([B("n", Nat), B("k", Nat), B("j", Call("Fin", Id("k"))),
                B("i", Call("Fin", Call("sub", Id("k"), Num(1))))],
                Eqn(Call("apply", Call("delta", Id("n"), Id("k"), Id("j")), Id("i")),
                    Call("ite", Eqn(Call("val", Id("i")), Call("val", Id("j"))), Num(1), Num(0)))),
                "The last label has zero displacement. Earlier labels translate one coordinate. An allocation may omit any labels.", DescribeRole.Definition),
            Item("sourceZ", "The source contraction", ReplicaArgs(Eqn(Call("sourceZ", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")),
                Call("sourceContraction", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")))),
                "sourceContraction sums over all x:Replica(n,k) to (V to ZMod(p)) the product over r of f(x(r)) times star(f(u maps to x(r+delta(n,k,c(u)))(u))).", DescribeRole.Definition),
            Item("nativeZ", "The native contraction", ReplicaArgs(Eqn(Call("nativeZ", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")),
                Call("nativeContraction", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")))),
                "nativeContraction uses the same finite sum and product, with star on f(x(r)) and no star on the translated amplitude.", DescribeRole.Definition),
            Item("SPrime", "Normalized replica entropy", ReplicaArgs(Eqn(Call("SPrime", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")),
                Call("normalizedEntropy", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")))),
                "For k=1 the value is zero. Otherwise it is log of the real part of nativeZ(p,n,k,c,f) divided by nativeZ(p,1,k,c,f) to the power n^(k-1), multiplied by 1/((1-n)n^(k-2)). The occurrences of n in this real denominator are real casts.", DescribeRole.Definition),
            Item("replicaMatrix", "The rectangular replica matrix", Graph(All([B("n", Nat), B("k", Nat),
                B("c", Fun(Vertices, Call("Fin", Id("k")))), B("u", Id("L")), B("v", Id("R")),
                B("r", Call("Replica", Id("n"), Id("k"))), B("s", Call("Replica", Id("n"), Id("k")))],
                Imp(Nonzero(Id("n")), Eqn(Call("entry", Call("replicaMatrix", Id("n"), Id("k"), Id("A"), Id("c")), Call("pair", Id("u"), Id("r")), Call("pair", Id("v"), Id("s"))),
                    Call("weightedDifference", Id("A"), Id("c"), Id("u"), Id("v"), Id("r"), Id("s")))))),
                "The entry is A(u,v) times the difference of the indicators s=r and s=r+delta(c(inr(v)))-delta(c(inl(u))). Rows are L times Replica(n,k); columns are R times Replica(n,k).", DescribeRole.Definition),
            Item("native_eq_conj_source", "Conjugating the finite contraction", ReplicaArgs(
                Eqn(Call("nativeZ", Id("p"), Id("n"), Id("k"), Id("c"), Id("f")),
                    Call("star", Call("sourceZ", Id("p"), Id("n"), Id("k"), Id("c"), Id("f"))))),
                "Conjugation distributes over the finite sum and product and exchanges the two amplitude factors.", DescribeRole.Theorem),
            Item("scale_sq", "Squared normalization factor", All([B("p", Nat), B("V", Call("FiniteType"))],
                Imp(Nonzero(Id("p")), Eqn(Call("pow", Call("norm", Call("amplitudeScale", Id("p"), Id("V"))), Num(2)),
                    Call("inv", Call("pow", Call("ofNatReal", Id("p")), Call("card", Id("V"))))))),
                "The real square-root identity applies because p is positive. This helper is used by the actual source contraction proof.", DescribeRole.Lemma),
            Item("graphState_normalized", "Unit Hilbert norm", Graph(Eqn(Call("sumNormSq", Call("graphState", Id("A"))), Num(1))),
                "For nonzero p, every phase has absolute value one and there are p^card(L+R) configurations. Their normalized squared absolute values sum to one, including when either or both sides are empty.", DescribeRole.Theorem),
            Item("nativeZ_one", "The index-one contraction", All([B("V", Call("FiniteType")), B("p", Nat), B("k", Nat),
                B("c", Fun(Id("V"), Call("Fin", Id("k")))), B("f", Fun(Fun(Id("V"), Z), C))],
                Imp(Nonzero(Id("p")), Eqn(Call("nativeZ", Id("p"), Num(1), Id("k"), Id("c"), Id("f")), Call("ofReal", Call("sumNormSq", Id("f")))))),
                "For nonzero p, the index-one replica group is a singleton and every translation is the identity. The contraction is exactly the complex embedding of the squared Hilbert norm.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
