using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PrimeLineReplicaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/PrimeLineReplica.";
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
    private static Formula X => Fun(I("V"), Z);
    private static Formula G => Call("Replica", I("n"), I("k"));
    private static Formula State => Call("lineState", I("o"), I("w"));
    private static Formula Rank => Call("rank", Call("lineConstraint", I("k"), I("o"), I("c"), I("w")));
    private static Formula NormalizedLine => Eqn(Call("apply", I("w"), I("o")), Num(1));
    private static Formula Params(Formula f) => All([
        B("V", Call("FiniteType")), B("p", Call("Nat")), B("n", Call("Nat")),
        B("k", Call("Nat")), B("o", I("V")), B("w", X), B("c", Fun(I("V"), Call("Fin", I("k"))))], f);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual replica contractions of uniform amplitudes supported on one-dimensional prime-field subspaces.",
        H("Uniform prime-field lines and translation constraints"), Blocks(
            Item("lineState", "The computational-basis line amplitude", All([
                B("V", Call("Type")), B("p", Call("Nat")), B("o", I("V")), B("w", X), B("x", X)],
                Imp(Nonzero(I("p")), Eqn(Call("lineState", I("o"), I("w"), I("x")),
                    Call("ite", Call("lineSupport", I("o"), I("w"), I("x")),
                        Call("ofReal", Call("inv", Call("sqrt", Call("ofNatReal", I("p"))))), Num(0))))),
                "lineSupport(o,w,x) means x(i)=w(i)x(o) for every i in V. The condition w(o)=1 makes the support a line with exactly p distinct configurations. The amplitude is defined directly on those configurations.", DescribeRole.Definition),
            Item("lineConstraint", "The actual support translation matrix", All([
                B("V", Call("Type")), B("p", Call("Nat")), B("n", Call("Nat")), B("k", Call("Nat")),
                B("o", I("V")), B("w", X), B("c", Fun(I("V"), Call("Fin", I("k")))),
                B("r", G), B("i", I("V")), B("s", G)], Imp(Nonzero(I("n")),
                    Eqn(Call("entry", Call("lineConstraint", I("k"), I("o"), I("c"), I("w")), Call("pair", I("r"), I("i")), I("s")),
                        Call("lineConstraintEntry", I("n"), I("k"), I("o"), I("w"), I("c"), I("r"), I("i"), I("s"))))),
                "The entry is w(i) times the indicator of s=r+delta(c(i)) minus the indicator of s=r+delta(c(o)). Thus multiplying by t gives w(i)(t(r+delta(c(i)))-t(r+delta(c(o)))). Each party count uses its own replica group; no inverse of n is used.", DescribeRole.Definition),
            Item("lineState_replica", "The actual contraction equals an inverse rank power", Params(Imp(
                And(And(Call("Prime", I("p")), Nonzero(I("n"))), NormalizedLine), Eqn(
                    Call("nativeZ", I("p"), I("n"), I("k"), I("c"), State),
                    Call("inv", Call("pow", Call("ofNatComplex", I("p")), Rank))))),
                "Every contributing configuration lies on the support line at every replica. Reading its coordinate at o identifies it with t in the kernel of lineConstraint. The equivalence preserves the translated support constraints exactly. Rank-nullity gives the kernel cardinality, and the squared amplitude contributes p to the power minus the full replica cardinality. This is an equality of the actual finite contraction.", DescribeRole.Theorem),
            Item("lineState_normalized", "Unit squared Hilbert norm", All([
                B("V", Call("FiniteType")), B("p", Call("Nat")), B("o", I("V")), B("w", X)],
                Imp(And(Nonzero(I("p")), NormalizedLine), Eqn(Call("sumNormSq", State), Num(1)))),
                "The support equivalence sends a in ZMod(p) to the configuration i maps to w(i)a; its inverse reads the coordinate at o. Each squared nonzero amplitude is 1/p.", DescribeRole.Theorem),
            Item("lineState_entropy", "The normalized entropy from translation rank", Params(Imp(
                And(And(And(Call("Prime", I("p")), Nonzero(I("n"))), NormalizedLine),
                    And(Call("le", Num(2), I("n")), Call("le", Num(2), I("k")))), Eqn(
                    Call("SPrime", I("p"), I("n"), I("k"), I("c"), State),
                    Call("div", Call("mul", Call("ofNatReal", Rank), Call("log", Call("ofNatReal", I("p")))),
                        Call("mul", Call("sub", Call("ofNatReal", I("n")), Num(1)),
                            Call("pow", Call("ofNatReal", I("n")), Call("sub", I("k"), Num(2)))))))),
                "The index-one contraction is one by actual Hilbert normalization. The logarithm and nonzero n-1 denominator then give this entropy. Bell-product and GHZ amplitudes are explicit consumers via their actual support lines.", DescribeRole.Theorem))));

    private static DocumentBlock Item(string name, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace("_", "-").ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
