using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class HeredityGraphRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.";
    private static readonly LibraryNoteRef Survey = LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single presented associated digraph does not detect heredity.",
        H("Hereditary evolution algebras and presented graphs"),
        Blocks(
            Node("claim", Eqn(Name("claim"), ClaimBody()),
                "Question 12 in section 2.2.2, p. 22 asks “Is this property detected by the graphs?” The formula selects detection from one associated support digraph of a presented natural basis. It compares two evolution algebras over the same characteristic-zero field, with natural bases indexed by the same finite type. Equal directed support is asserted to give equivalent heredity status. Heredity requires an intrinsic natural basis for every multiplication-closed subspace with its inherited product.",
                AssessedProvenance.FromLiterature(Survey), DescribeRole.Definition),
            Node("result", new Formula.Not(Parenthesized(ClaimBody())),
                "Over ℚ, take the three-dimensional dot-product algebra A with output along (1, 1, 1) and algebra B with square-coordinate columns (−3, 1, 2), (4, −1, −3), (8, −3, −5). Both standard coordinate bases are natural and give the same complete digraph, including loops. A is hereditary because the restricted symmetric form on each closed subspace admits an orthogonal basis. In B the closed plane x₀+x₁+x₂=0 has basis (−3, 2, 1), (2, −1, −1) and product (s,t)(u,v)=(su,sv+tu) in those coordinates. The mixed-product equations for a natural basis would force its scalar and nilpotent coordinate functionals to be proportional, contradicting their values on the second displayed vector. The counterexample therefore refutes detection from one presented support digraph. Detection from the entire collection of associated graphs over all natural bases is a separate question.",
                AssessedProvenance.FromRepo(Survey), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("kmv-q12-heredity-graph-detection"), ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name), H(name),
        StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(DefinitionDsl.Text(prose))), role,
        openProblemResolutionClaim: resolution);

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Qualified(string owner, string name) => Seq(Name(owner), Dot, Name(name));
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula All(Formula x, Formula type, Formula body) => Seq(Forall, Sp,
        Parenthesized(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, Parenthesized(body));
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Eqn(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Iff(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Iff, Parenthesized(right));
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula Type => Name("Type");
    private static Formula K => X("k");
    private static Formula V => X("V");
    private static Formula W => X("W");
    private static Formula ScalarMap => Apply(Qualified("RingHom", "id"), K);
    private static Formula Product(Formula carrier) =>
        Call("LinearMap", ScalarMap, carrier, Call("LinearMap", ScalarMap, carrier, carrier));
    private static Formula Basis(Formula index, Formula carrier) =>
        Apply(Qualified("Module", "Basis"), index, K, carrier);
    private static Formula Evolution(Formula product) => Apply(Qualified("DerivationAnnihilatorObstruction", "IsEvolutionAlgebra"), product);
    private static Formula Hereditary(Formula product) => Apply(Qualified("DirectSumHeredityRefutation", "Hereditary"), product);
    private static Formula Natural(Formula product, Formula basis) => All(X("i"), Iota, All(X("j"), Iota,
        Imp(Ne(X("i"), X("j")), Eqn(Apply(product, Apply(basis, X("i")), Apply(basis, X("j"))), D(0)))));
    private static Formula Graph(Formula product, Formula basis) => Apply(Qualified("DegenerateGraphBalanceRefutation", "associatedGraph"), product, basis);

    private static Formula ClaimBody()
    {
        var index = Iota;
        var basisV = X("b");
        var basisW = X("c");
        var sameGraph = Eqn(Graph(Mu, basisV), Graph(Nu, basisW));
        var sameHeredity = Iff(Hereditary(Mu), Hereditary(Nu));
        var naturalBases = Imp(Natural(Mu, basisV),
            Imp(Natural(Nu, basisW), Imp(sameGraph, sameHeredity)));
        var premises = Imp(Evolution(Mu), Imp(Evolution(Nu), naturalBases));
        var presentations = All(Mu, Product(V), All(Nu, Product(W),
            All(basisV, Basis(index, V), All(basisW, Basis(index, W), premises))));
        var instances = Instance(Call("AddCommGroup", V), Instance(Call("Module", K, V),
            Instance(Call("AddCommGroup", W), Instance(Call("Module", K, W),
                Instance(Call("Finite", index), presentations)))));
        return All(K, Type, Instance(Call("Field", K), Instance(Call("CharZero", K),
            All(V, Type, All(W, Type, All(index, Type, instances))))));
    }
}
