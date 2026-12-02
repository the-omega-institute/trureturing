using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class DihedralHomInertiaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/DihedralHomInertia.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit dihedral Hom decomposition transports actual inertia invariants and factors their Frobenius characteristic polynomial.",
        H("Dihedral Hom decompositions retain ramified factors"),
        Blocks(
            Paragraph(Text(
                "Let k be any field and m any natural number, including zero. Write Dm for "
                + "Mathlib's DihedralGroup m, whose elements are rotations r(i) and reflections "
                + "sr(i)=s*r(i), with i in ZMod m. A cyclic character is a homomorphism from "
                + "Multiplicative(ZMod m) to the units of k. For such a character chi, write "
                + "a=chi(i); then chi(-i)=a^-1. No primitivity or nontriviality is assumed.")),
            Describe.Lean(
                DescribeId.Create("cyclic-character-dihedral-action"),
                DeclarationHandle.Create(Prefix + "dihedralRepresentation"),
                H("A cyclic character defines the actual two-dimensional action"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("m", C("Nat")), B("chi", Characters()),
                    B("g", C("DihedralGroup", F.Id("m")))],
                    Eq(C("rho", F.Id("chi"), F.Id("g")), C("toLin", C("A", F.Id("chi"), F.Id("g")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The carrier is Fin 2 -> k. The matrix A(chi,r(i)) is diag(a,a^-1), "
                    + "and A(chi,sr(i)) is [[0,a^-1],[a,0]]. The four constructor products "
                    + "verify the representation laws. For m=0 the cyclic parameter is Z "
                    + "and Dm is the infinite dihedral group."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("image-normalizer-frobenius-on-fixed-vectors"),
                DeclarationHandle.Create(Prefix + "inertiaFrobenius"),
                H("An image normalizer acts on actual inertia invariants"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("G", C("Group")), B("H", C("Group")),
                    B("W", C("VectorSpace", F.Id("k"))),
                    B("rho", C("Representation", F.Id("k"), F.Id("H"), F.Id("W"))),
                    B("pi", C("Hom", F.Id("G"), F.Id("H"))),
                    B("I", C("Subgroup", F.Id("G"))), B("phi", F.Id("G"))],
                    Imp(Normalizes(), All([
                        B("v", C("Inv", F.Id("rho"), F.Id("pi"), F.Id("I")))],
                        Eq(C("Frob", F.Id("rho"), F.Id("pi"), F.Id("I"), F.Id("phi"), F.Id("v")),
                            C("act", F.Id("rho"), C("pi", F.Id("phi")), F.Id("v"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Inv(rho,pi,I) is the invariant submodule of rho pulled back by pi and "
                    + "restricted to I. For i in I, image normalization writes "
                    + "pi(phi)^-1*pi(i)*pi(phi)=pi(j) for some j in I. Thus rho(pi(phi)) "
                    + "preserves this submodule. Neither I nor G must be finite, and phi "
                    + "need not normalize I itself."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dihedral-hom-inertia-characteristic-polynomial-product"),
                DeclarationHandle.Create(Prefix + "inertia_hom_charpoly"),
                H("The Hom Frobenius polynomial is the product of two induced factors"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("m", C("Nat")), B("G", C("Group")),
                    B("chi", Characters()), B("psi", Characters()),
                    B("pi", C("Hom", F.Id("G"), C("DihedralGroup", F.Id("m")))),
                    B("I", C("Subgroup", F.Id("G"))), B("phi", F.Id("G"))],
                    Imp(Normalizes(), Eq(
                        Characteristic(C("HomAction", C("rho", F.Id("psi")), C("rho", F.Id("chi")))),
                        C("mul", Characteristic(C("rho", C("div", F.Id("chi"), F.Id("psi")))),
                            Characteristic(C("rho", C("mul", F.Id("chi"), F.Id("psi"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "HomAction(rho(psi),rho(chi)) is Mathlib's genuine linHom action "
                        + "X -> rho(chi)(g)*X*rho(psi)(g^-1), on all linear maps k^2 -> k^2. "
                        + "The coordinate map C(X)=((X00,X11),(X01,X10)) is a linear "
                        + "equivalence, with inverse ((d0,d1),(o0,o1)) -> [[d0,o0],[o1,d1]]. "
                        + "A rotation acts on the diagonal pair through chi/psi and on the "
                        + "off-diagonal pair through chi*psi; the reflection formulas have "
                        + "the same two actions. This constructs the equivariant decomposition.")),
                    Paragraph(Text(
                        "Equivariance restricts C to a linear equivalence from the actual "
                        + "Hom inertia invariants to the product of the two induced invariant "
                        + "spaces. Its inverse preserves fixed vectors by injectivity of C. "
                        + "For any phi satisfying image normalization, this restricted map "
                        + "conjugates Frobenius to the product endomorphism. Conjugacy invariance "
                        + "and the characteristic polynomial of a product endomorphism give the "
                        + "displayed identity. Zero-dimensional invariant spaces contribute 1.")),
                    Paragraph(Text(
                        "The carrier is not Hom of the two invariant spaces. When the inertia "
                        + "image is generated by s=sr(0), the latter has dimension one, whereas the fixed matrices "
                        + "in the actual Hom are [[x,y],[y,x]], of dimension two. No averaging "
                        + "over inertia is used; characteristic two is allowed.")),
                    Paragraph(Text(
                        "For an odd-order finite character theta, a square root eta in its "
                        + "cyclic character group makes End(rho(eta)) isomorphic to rho(1) + rho(theta). "
                        + "When the field has characteristic different from two, rho(1) "
                        + "splits as the trivial and quadratic sign representations. This is "
                        + "the classical dihedral tensor identity, also used by Duke and Li, "
                        + "Harmonic Maass forms of weight one, Proposition 3.1, "
                        + "https://www.math.ucla.edu/~wdduke/preprints/weight%20one.pdf. "
                        + "The present theorem supplies the explicit invariant-space transport "
                        + "for its local factors; it asserts no positivity or prime-sum bound. "
                        + "Arithmetic realization, target-preserving theta norms and the uniform "
                        + "analytic estimates needed beyond Dirichlet GRH remain separate obligations."))),
                DescribeRole.Theorem)),
        []));

    private static Formula.BoundVariable B(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Characters() =>
        C("Hom", C("Multiplicative", C("ZMod", F.Id("m"))), C("Units", F.Id("k")));
    private static Formula Normalizes() =>
        C("normalizes", C("pi", F.Id("phi")), C("image", F.Id("pi"), F.Id("I")));
    private static Formula Characteristic(Formula representation) =>
        C("charpoly", C("Frob", representation, F.Id("pi"), F.Id("I"), F.Id("phi")));
}
