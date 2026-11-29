using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class TensorProductHeredityRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tensor product of hereditary evolution algebras can fail to be hereditary.",
        H("Tensor products and intrinsic evolution subalgebras"),
        Blocks(
            Node("tensorProduct", TensorProductFormula(),
                "The two factor multiplications induce a bilinear multiplication on the algebraic tensor product over K. Mathlib's TensorProduct.map₂ uses the tensor product of linear maps and the universal property to extend the displayed pure-tensor identity to arbitrary tensors.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Definition),
            Node("claim", Eqn(Name("claim"), ClaimBody()),
                "Question 12 in section 2.2.2 asks “Is this property detected by the graphs? Is it preserved by tensor products and direct sums?” The formula selects tensor-product preservation. The field is arbitrary, and the coordinate spaces represent all finite dimensions, including zero. Each evolution algebra has commutative bilinear multiplication and an actual natural basis, whose distinct vectors have zero mixed products. Heredity requires every multiplication-closed linear subspace, including the whole space and zero, to have its own natural basis for the inherited multiplication.",
                AssessedProvenance.FromLiterature(Source), DescribeRole.Definition),
            Node("result", Seq(Neg, Sp, Parenthesized(ClaimBody())),
                "Over the field with two elements take both factors with coordinate basis e₀, e₁, zero mixed products and both squares equal to e₀ + e₁. The whole factor has this natural basis, and every proper subspace has dimension at most one. In the tensor basis ordered as (0,0), (0,1), (1,0), (1,1), multiplication is the coordinate dot product times the tensor w = (e₀ + e₁) ⊗ (e₀ + e₁), whose coordinates are all one. The kernel of the coordinate sum is closed because w belongs to it. Every square in that kernel vanishes. The vectors with coordinates (1,1,0,0) and (0,1,1,0) have product w, which is nonzero. In a natural basis all mixed products would vanish as well, so bilinearity would make the product identically zero.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("kmv-q12-tensor-heredity"), ResolutionKind.Refuted)))));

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
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Type => Name("Type");
    private static Formula K => X("K");
    private static Formula V => X("V");
    private static Formula W => X("W");
    private static Formula Product(Formula carrier) =>
        Call("LinearMap", K, carrier, Call("LinearMap", K, carrier, carrier));
    private static Formula Space(Formula n) => Parenthesized(Seq(Call("Fin", n), Sp, To, Sp, K));
    private static Formula Evolution(Formula product) => Apply(
        Qualified("DerivationAnnihilatorObstruction", "IsEvolutionAlgebra"), product);
    private static Formula Hereditary(Formula product) => Apply(
        Qualified("DirectSumHeredityRefutation", "Hereditary"), product);
    private static Formula Tmul(Formula x, Formula y) => Apply(Qualified("TensorProduct", "tmul"), K, x, y);
    private static Formula ModuleContext(Formula carrier, Formula body) =>
        All(carrier, Type, Instance(Call("AddCommGroup", carrier), Instance(Call("Module", K, carrier), body)));
    private static Formula OverField(Formula body) => All(K, Type, Instance(Call("Field", K), body));

    private static Formula TensorProductFormula()
    {
        Formula x = X("x"), y = X("y"), u = X("u"), v = X("v");
        var law = Eqn(Call("tensorProduct", Mu, Nu, Tmul(x, y), Tmul(u, v)),
            Tmul(Apply(Mu, x, u), Apply(Nu, y, v)));
        return OverField(ModuleContext(V, ModuleContext(W,
            All(Mu, Product(V), All(Nu, Product(W),
            All(x, V, All(y, W, All(u, V, All(v, W, law)))))))));
    }

    private static Formula ClaimBody()
    {
        Formula m = X("m"), n = X("n"), naturals = Seq(Mathbb, Grp(X("N")));
        var preservation = Imp(Evolution(Mu), Imp(Evolution(Nu),
            Imp(Hereditary(Mu), Imp(Hereditary(Nu), Hereditary(Call("tensorProduct", Mu, Nu))))));
        return OverField(All(m, naturals, All(n, naturals,
            All(Mu, Product(Space(m)), All(Nu, Product(Space(n)), preservation)))));
    }
}
