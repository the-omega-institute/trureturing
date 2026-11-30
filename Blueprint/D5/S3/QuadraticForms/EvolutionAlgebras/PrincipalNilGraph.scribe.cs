using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class PrincipalNilGraphDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Name(name), args);
    private static Formula All(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), type, body);
    private static Formula Some(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(x), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Not(Formula a) => Seq(Neg, Sp, Open, a, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Arrow(Formula a, Formula b) => Seq(Open, a, Sp, To, Sp, b, Close);
    private static Formula Inst(Formula a, Formula b) => Seq(OpenBracket, a, CloseBracket, Sp, b);
    private static Formula Type => Name("Type");
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula K => X("K");
    private static Formula V => X("V");
    private static Formula I => X("I");
    private static Formula Mu => X("mu");
    private static Formula B => X("b");
    private static Formula E => X("E");
    private static Formula N => X("N");
    private static Formula n => X("n");
    private static Formula Bilinear => Call("LinearMap", K, V, Call("LinearMap", K, V, V));
    private static Formula RelationType => Arrow(I, Arrow(I, Name("Prop")));
    private static Formula FieldContext(Formula body) =>
        All("K", Type, Inst(Call("Field", K), All("V", Type,
            Inst(Call("AddCommGroup", V), Inst(Call("Module", K, V),
                All("mu", Bilinear, body))))));
    private static Formula BasisContext(Formula body) =>
        FieldContext(All("I", Type, All("b", Call("Basis", I, K, V), body)));
    private static Formula OffDiagonal => All("i", I, All("j", I,
        Imp(Ne(X("i"), X("j")), Eq(App(Mu, App(B, X("i")), App(B, X("j"))), D(0)))));
    private static Formula Graph => Call("edge", Mu, B);
    private static Formula P(Formula x, Formula r) => Call("principalIter", Mu, x, r);
    private static Formula Walk(Formula e, Formula length, Formula a, Formula z) => Call("Walk", e, length, a, z);
    private static Formula Acyclic => Call("Acyclic", Graph);
    private static Formula Nil => All("x", V, Some("n", Nat, Eq(P(X("x"), n), D(0))));
    private static Formula Bounded(Formula length) => All("x", V, Eq(P(X("x"), length), D(0)));
    private static Formula NoWalk => All("a", I, All("z", I, Not(Walk(Graph, n, X("a"), X("z")))));
    private static Formula Bound => Eq(Call("ordinaryPower", Mu,
        Add(new Formula.Power(D(2), Sub(N, D(2))), D(1))), Name("bot"));
    private static Formula BoundStatement => All("N", Nat,
        Imp(Le(D(2), N), Imp(Bounded(Sub(N, D(1))), Bound)));

    private static DocumentBlock.Describe Desc(string name, string title, Formula statement,
        string prose, DescribeRole role = DescribeRole.Theorem, bool literature = false,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(statement)),
            literature ? AssessedProvenance.FromLiterature(Survey) : AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Principal nilness and ordinary nilpotence for arbitrary Hamel evolution algebras.",
        H("Principal nilness and the natural-basis graph"), Blocks(
            Desc("edge", "Natural-basis graph", BasisContext(All("i", I, All("j", I,
                Iff(App(Graph, X("i"), X("j")),
                    Ne(Call("repr", B, App(Mu, App(B, X("i")), App(B, X("i"))), X("j")), D(0)))))),
                "The ordered arrow i to j is present exactly when the j-coordinate of the square of b(i) is nonzero. Loops are permitted.",
                DescribeRole.Definition, true),
            Desc("Walk", "Finite directed walk", All("I", Type, All("E", RelationType, All("n", Nat,
                All("a", I, All("z", I, Iff(Walk(E, n, X("a"), X("z")),
                    Some("p", Call("Path", E, X("a"), X("z")), Eq(Call("length", X("p")), n)))))))),
                "Path is Mathlib's quiver path with arrows from i to j given by PLift of E(i,j). "
                + "The path can repeat vertices. At length zero the endpoints coincide.",
                DescribeRole.Definition),
            Desc("Acyclic", "Acyclicity", All("I", Type, All("E", RelationType,
                Iff(Call("Acyclic", E), All("n", Nat, Imp(Lt(D(0), n),
                    All("a", I, Not(Walk(E, n, X("a"), X("a"))))))))),
                "Every nonempty finite closed directed walk contains a directed cycle. The absence of all such walks includes the exclusion of loops.",
                DescribeRole.Definition),
            Desc("principalIter", "Principal powers", FieldContext(All("x", V,
                And(Eq(P(X("x"), D(0)), X("x")), All("n", Nat,
                    Eq(P(X("x"), Add(n, D(1))), App(Mu, P(X("x"), n), X("x"))))))),
                "The index n denotes exponent n+1. Right multiplication by x gives the next principal power, as in the survey's section 1.5.",
                DescribeRole.Definition, true),
            Desc("principal_nil_iff_acyclic", "Principal nilness if and only if acyclicity",
                BasisContext(Imp(OffDiagonal, Iff(Nil, Acyclic))),
                "Question 15, first clause. All fields, all Hamel natural bases, and all dimensions are allowed. "
                + "The coefficient of a product with a fixed element is a sum over that element's finite support. "
                + "A nonzero principal power yields a walk whose source vertices belong to this support. "
                + "When the graph has no directed closed walk, these vertices are distinct and eventually exceed the support cardinality. "
                + "Conversely a shortest nonempty closed walk has only the cycle arrows within its vertex set. "
                + "For the sum of those basis vertices, every cycle coordinate remains nonzero under successive right multiplications. "
                + "The shortest-cycle mechanism extends Elduque and Labra's finite-dimensional argument."),
            Desc("bounded_principal_iff_no_walk", "Uniform principal exponent and directed-walk length",
                BasisContext(Imp(OffDiagonal, All("n", Nat, Iff(Bounded(n), NoWalk)))),
                "A length-zero walk exists exactly when the basis index type is inhabited. The first powers all vanish exactly when the basis is empty. "
                + "For positive n, a common exponent n+1 forces acyclicity. Take the sum of the n source vertices of a hypothetical length-n walk. "
                + "Acyclicity forbids a backward arrow among these vertices. After r multiplications, the coordinates at positions below r vanish "
                + "and the coordinate at r is the product of the first r edge coefficients. Its last value is nonzero, over every field. "
                + "Conversely, a nonzero principal power gives a walk of exactly n arrows."),
            Desc("ordinaryPower_eq_bot_of_bounded_principal", "All-bracketing nilpotence bound",
                BasisContext(Imp(OffDiagonal, BoundStatement)),
                "Question 15, second clause. The theorem applies to every Hamel basis cardinality and gives ordinary nilpotence without a finite generation hypothesis. "
                + "If the common exponent is one, the algebra is zero and exponent two also works. "
                + "With exponent N at least two, no walk has length N-1. For each m, span the basis vectors which are endpoints "
                + "of a walk of length l with m at most 2 to the power l. Two factors at the same basis index have a square "
                + "supported on endpoints of walks one arrow longer. The resulting filtration is multiplicative for all degree splits. "
                + "The filtration in degree 2^(N-2)+1 is zero. The existing ordinaryPower and power_le_filtration yield the bound.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kmv-2026-question-15-bounded-principal-nil"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Prefix + "principal_nil_iff_acyclic")]))
        )));
}
