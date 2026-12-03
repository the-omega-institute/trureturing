using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class QuaternionHomInertiaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/QuaternionHomInertia.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quaternion Hom decompositions retain the square parameter on actual inertia invariants.",
        H("Nonsplit quaternion local factors"),
        Blocks(
            Paragraph(Text(
                "Let k be any field and n any natural number. Write Qn for Mathlib's "
                + "QuaternionGroup n. Its elements are a(i) and xa(i)=c*a(i), with i in "
                + "ZMod(2*n), c*a(i)*c^-1=a(-i) and c^2=a(n). A cyclic character chi "
                + "takes values in k's units. Put delta_chi=chi(n); its square is one, "
                + "but it need not be one. No nonzero-n or characteristic restriction is imposed.")),
            Describe.Lean(
                DescribeId.Create("cyclic-character-quaternion-action"),
                DeclarationHandle.Create(Prefix + "quaternionRepresentation"),
                H("A cyclic character retains the central square"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("n", C("Nat")), B("chi", Characters()),
                    B("g", C("QuaternionGroup", F.Id("n")))],
                    Eq(C("rho", F.Id("chi"), F.Id("g")), C("toLin", C("A", F.Id("chi"), F.Id("g")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The carrier is Fin 2 -> k. Write z=chi(i). The matrix A(chi,a(i)) "
                    + "is diag(z,z^-1), and A(chi,xa(i)) is [[0,delta_chi*z^-1],[z,0]]. "
                    + "Thus rho(chi)(c)^2=delta_chi*Id. The four constructor products give "
                    + "the representation laws, including the central square in the product "
                    + "of two xa-elements. At n=0 the group is infinite dihedral; n=1 is allowed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("quaternion-hom-inertia-characteristic-polynomial-product"),
                DeclarationHandle.Create(Prefix + "inertia_hom_charpoly"),
                H("The Hom Frobenius polynomial is the product of two induced factors"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("n", C("Nat")), B("G", C("Group")),
                    B("chi", Characters()), B("psi", Characters()),
                    B("pi", C("Hom", F.Id("G"), C("QuaternionGroup", F.Id("n")))),
                    B("I", C("Subgroup", F.Id("G"))), B("phi", F.Id("G"))],
                    Imp(Normalizes(), Eq(
                        Characteristic(C("HomAction", C("rho", F.Id("psi")), C("rho", F.Id("chi")))),
                        C("mul", Characteristic(C("rho", C("div", F.Id("chi"), F.Id("psi")))),
                            Characteristic(C("rho", C("mul", F.Id("chi"), F.Id("psi"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "HomAction(rho(psi),rho(chi)) is the ordinary action "
                        + "X -> rho(chi)(g)*X*rho(psi)(g^-1). Let d=delta_psi. The linear "
                        + "equivalence F_d(X)=((X00,X11),(X01,d*X10)) has inverse "
                        + "((u,v),(x,y)) -> [[u,x],[d^-1*y,v]]. On a(i), the first pair "
                        + "has diagonal entries (chi/psi)(i) and (chi/psi)(i)^-1; the second "
                        + "has diagonal entries (chi*psi)(i) and (chi*psi)(i)^-1. "
                        + "For c, write e=delta_chi. Its Hom action sends X to "
                        + "[[e*d^-1*X11,e*X10],[d^-1*X01,X00]]. Applying F_d gives the "
                        + "two constituent c-actions with parameters e/d and e*d, respectively. "
                        + "The relation d^2=1 verifies the second pair; e=d is not assumed.")),
                    Paragraph(Text(
                        "For an arbitrary group G, homomorphism pi:G->Qn, subgroup I and "
                        + "element phi, assume pi(phi) normalizes pi(I). Frob denotes "
                        + "DihedralHomInertia.inertiaFrobenius on the actual I-fixed submodule "
                        + "of the pulled-back representation. Equivariance of F_d restricts it "
                        + "to these invariant spaces and conjugates the Hom Frobenius to the "
                        + "product Frobenius. Characteristic polynomials therefore multiply "
                        + "as displayed. Inertia need not be finite and no averaging is used. "
                        + "Zero-dimensional constituent invariant spaces contribute polynomial one.")),
                    Paragraph(Text(
                        "Actual Hom invariants cannot be replaced by Hom of the input "
                        + "invariants. Over the complex numbers, for Q8 take chi=psi with "
                        + "chi(1)=i, so both square parameters are -1; "
                        + "central inertia acts by minus the identity on each input, while "
                        + "its conjugation action fixes every endomorphism. The unscaled "
                        + "dihedral entry map also fails: conjugation by [[0,-1],[1,0]] "
                        + "sends E01 to -E10, so the factor d in F_d is necessary.")),
                    Paragraph(Text(
                        "This is the classical index-two induced-Hom identity with an explicit "
                        + "cocycle-aware realization. The two output square parameters remain "
                        + "part of the ordinary representations; they are not a projective "
                        + "multiplier. It provides a local ingredient for induced Hecke and "
                        + "Artin factors. An abstract quaternion extension is not automatically "
                        + "a global imaginary-quadratic Artin realization: genuine complex "
                        + "conjugation splits finite quotients retaining that quadratic field. "
                        + "No arithmetic realization, target-preserving theta norm or centered "
                        + "one-sided prime estimate follows from this polynomial identity."))),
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
        C("Hom", C("Multiplicative", C("ZMod", C("mul", D(2), F.Id("n")))), C("Units", F.Id("k")));
    private static Formula Normalizes() =>
        C("normalizes", C("pi", F.Id("phi")), C("image", F.Id("pi"), F.Id("I")));
    private static Formula Characteristic(Formula representation) =>
        C("charpoly", C("Frob", representation, F.Id("pi"), F.Id("I"), F.Id("phi")));
}
