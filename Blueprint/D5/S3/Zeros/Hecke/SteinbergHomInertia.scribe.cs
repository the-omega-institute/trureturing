using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class SteinbergHomInertiaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/SteinbergHomInertia.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual inertia-equivariant Steinberg Hom monodromy kernel has two Frobenius blocks.",
        H("Steinberg Hom kernels with common inertia"),
        Blocks(
            Paragraph(Text(
                "Let k be a field, J a monoid, and rho and sigma representations of J on "
                + "k-vector spaces U and V. Both doubled spaces carry diagonal inertia and "
                + "lowering monodromy N(x,y)=(y,0). Inertia can be infinite or nonsemisimple. "
                + "The calculation uses actual inertia intertwiners and requires no averaging.")),
            Describe.Lean(DescribeId.Create("actual-inertia-monodromy-kernel"),
                DeclarationHandle.Create(Prefix + "homKernel"),
                H("The actual common-inertia kernel"),
                StatementSource.FromAuthor(All(Base().Concat(new[] {
                    Bv("T", C("IntertwiningMap", C("double", F.Id("rho")),
                        C("double", F.Id("sigma")))) }).ToArray(),
                    Iff(C("mem", F.Id("T"), K()),
                        Eq(C("compose", C("lowering", F.Id("V")), F.Id("T")),
                            C("compose", F.Id("T"), C("lowering", F.Id("U"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "K is the submodule of inertia-equivariant maps T:U squared -> V squared "
                    + "satisfying N_V T=T N_U. This is the inertia-fixed kernel of Hom monodromy. "
                    + "Taking Hom between the individual monodromy kernels gives a different space in general."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-block-kernel-reconstruction"),
                DeclarationHandle.Create(Prefix + "blockEquiv"),
                H("Both inertia-intertwining blocks are retained"),
                StatementSource.FromAuthor(All(Base(),
                    C("LinearEquiv", K(), C("Product", M(), M())))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Put M=Hom_J(U,V). The equivalence E:K -> M times M extracts the top-left "
                    + "and top-right blocks a and b. Its inverse is T_ab(x,y)=(a x+b y,a y). "
                    + "Indeed, writing T as four blocks, the equation N_V T=T N_U forces the "
                    + "bottom-left block to vanish and the bottom-right block to equal a. "
                    + "Inertia intertwining then says exactly that a and b belong to M. "
                    + "Reconstruction works in arbitrary dimension and characteristic."))),
                DescribeRole.Definition),
            Paragraph(Text(
                "Let theta be one automorphism of J, A an invertible linear operator on U, "
                + "and B any linear endomorphism of V. Assume A rho(g)=rho(theta(g)) A and "
                + "B sigma(g)=sigma(theta(g)) B for every g. Both covariance assumptions use the same theta; "
                + "commutation with individual inertia operators is not assumed. Let c be a unit of k.")),
            Describe.Lean(DescribeId.Create("inertia-frobenius-on-multiplicities"),
                DeclarationHandle.Create(Prefix + "inertiaFrobenius"),
                H("Frobenius on inertia intertwiners"),
                StatementSource.FromAuthor(All(NormalizerParameters().Concat(new[] { Bv("a", M()) }).ToArray(),
                    Imp(Covariance(), Eq(C("apply", H0(), F.Id("a")),
                        C("compose", F.Id("B"), C("compose", F.Id("a"), C("inverse", F.Id("A")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "H(a)=B a A inverse preserves M. Move rho(g) past A inverse using "
                    + "theta inverse, apply the intertwining relation for a, and then move "
                    + "sigma(theta inverse(g)) past B. Invertibility of B is unnecessary."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("actual-steinberg-hom-frobenius"),
                DeclarationHandle.Create(Prefix + "homFrobenius"),
                H("Restriction of the actual doubled Hom action"),
                StatementSource.FromAuthor(All(Parameters().Concat(new[] { Bv("T", K()) }).ToArray(),
                    Imp(Covariance(), Eq(C("apply", Phi(), F.Id("T")),
                        C("compose", C("targetDouble", F.Id("B"), F.Id("c")),
                            C("compose", F.Id("T"), C("inverse",
                                C("sourceDouble", F.Id("A"), F.Id("c"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use F_U(x,y)=(A x,c A y) and F_V(x,y)=(B x,c B y). The operator Phi "
                    + "is the restriction of T -> F_V T F_U inverse to K. Direct evaluation "
                    + "on T_ab gives T_(H(a),c inverse H(b)), proving stability of the actual "
                    + "kernel. Thus E conjugates Phi to H direct-sum c inverse H."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("all-power-steinberg-hom-trace"),
                DeclarationHandle.Create(Prefix + "steinberg_hom_trace"),
                H("The second Frobenius weight survives every power"),
                StatementSource.FromAuthor(All(Parameters().Concat(new[] {
                    Bv("n", C("Natural")) }).ToArray(),
                    Imp(And(Covariance(), And(C("FiniteDimensional", F.Id("k"), F.Id("U")),
                        C("FiniteDimensional", F.Id("k"), F.Id("V")))),
                        Eq(C("trace", K(), C("pow", Phi(), F.Id("n"))),
                            C("mul", C("add", D(1), C("pow", C("inverse", F.Id("c")), F.Id("n"))),
                                C("trace", M(), C("pow", H0(), F.Id("n")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Taking powers of the constructed conjugacy gives H^n direct-sum "
                        + "c^(-n) H^n. Trace is invariant under conjugacy, additive on this "
                        + "product and linear under scaling. Hence tr(Phi^n)=(1+c^(-n))tr(H^n) "
                        + "for every natural n, including n=0 and zero-dimensional spaces.")),
                    Paragraph(Text(
                        "For geometric Frobenius F N F inverse=q inverse N, set c=q. "
                        + "The resulting weight 1+q^(-n) is the length-two to length-two "
                        + "Steinberg Hom kernel. A common scalar centering on both doubled "
                        + "Frobenius operators cancels in their Hom action. Actual inertia "
                        + "intertwiners preserve the ramified contribution.")),
                    Paragraph(Text(
                        "This local identity supplies one entry of a Weil-Deligne Hom trace "
                        + "calculation. It does not prove a global theta norm formula, "
                        + "arithmetic denominator control, a one-sided prime bound, "
                        + "zero noncancellation or Hecke, Dedekind, Artin or GL2 GRH."))),
                DescribeRole.Theorem)), []));

    private static Formula.BoundVariable Bv(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] vs, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. vs], body);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula K() => C("homKernel", F.Id("rho"), F.Id("sigma"));
    private static Formula M() => C("IntertwiningMap", F.Id("rho"), F.Id("sigma"));
    private static Formula H0() => C("inertiaFrobenius", F.Id("rho"), F.Id("sigma"), F.Id("theta"), F.Id("A"), F.Id("B"));
    private static Formula Phi() => C("homFrobenius", F.Id("rho"), F.Id("sigma"), F.Id("theta"), F.Id("A"), F.Id("B"), F.Id("c"));
    private static Formula Covariance() => All([Bv("g", F.Id("J"))], And(
        Eq(C("compose", F.Id("A"), C("apply", F.Id("rho"), F.Id("g"))),
            C("compose", C("apply", F.Id("rho"), C("apply", F.Id("theta"), F.Id("g"))), F.Id("A"))),
        Eq(C("compose", F.Id("B"), C("apply", F.Id("sigma"), F.Id("g"))),
            C("compose", C("apply", F.Id("sigma"), C("apply", F.Id("theta"), F.Id("g"))), F.Id("B")))));
    private static Formula.BoundVariable[] Base() => [
        Bv("k", C("Field")), Bv("J", C("Monoid")),
        Bv("U", C("VectorSpace", F.Id("k"))), Bv("V", C("VectorSpace", F.Id("k"))),
        Bv("rho", C("Representation", F.Id("k"), F.Id("J"), F.Id("U"))),
        Bv("sigma", C("Representation", F.Id("k"), F.Id("J"), F.Id("V"))) ];
    private static Formula.BoundVariable[] NormalizerParameters() => Base().Concat(new[] {
        Bv("theta", C("MulAut", F.Id("J"))), Bv("A", C("LinearAut", F.Id("k"), F.Id("U"))),
        Bv("B", C("End", F.Id("k"), F.Id("V"))) }).ToArray();
    private static Formula.BoundVariable[] Parameters() => NormalizerParameters().Concat(new[] {
        Bv("c", C("Units", F.Id("k"))) }).ToArray();
}
