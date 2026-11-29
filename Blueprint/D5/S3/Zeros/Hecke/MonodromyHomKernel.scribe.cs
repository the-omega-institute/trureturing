using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class MonodromyHomKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/MonodromyHomKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic monodromy Hom kernel is reconstructed from its final column, with exact Frobenius conjugacy.",
        H("Cyclic monodromy kernels and Frobenius"),
        Blocks(
            Paragraph(Text(
                "Let k be any field and V a k-vector space. Let N and B be endomorphisms of V, "
                + "and let alpha and c be nonzero field elements. Assume N B = c B N. "
                + "The source has basis e0,...,en, lowering monodromy J e0=0 and J ej=e(j-1), "
                + "and diagonal Frobenius F ej=alpha c^j ej. The target monodromy N need not "
                + "be nilpotent, and B need not be invertible.")),
            Describe.Lean(
                DescribeId.Create("lowering-jordan-source"),
                DeclarationHandle.Create(Prefix + "jordan"),
                H("The lowering source block"),
                StatementSource.FromAuthor(All([Bv("k", C("Field")), Bv("n", C("Natural"))],
                    And(Eq(C("apply", J(), E(D(0))), D(0)),
                        All([Bv("i", C("Fin", F.Id("n")))],
                            Eq(C("apply", J(), E(C("succ", F.Id("i")))), E(C("castSucc", F.Id("i")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The source is the function space Fin(n+1) -> k with its standard basis. "
                    + "The block is defined by its action on that basis. In particular n=0 "
                    + "gives a one-dimensional source with zero monodromy."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("actual-monodromy-hom-kernel"),
                DeclarationHandle.Create(Prefix + "homKernel"),
                H("Commutation defines the actual Hom kernel"),
                StatementSource.FromAuthor(All(Base().Concat(new[] {
                    Bv("X", C("LinearMap", F.Id("k"), Source(), F.Id("V"))) }).ToArray(),
                    Iff(C("mem", F.Id("X"), Hom()),
                        Eq(Compose(F.Id("N"), F.Id("X")), Compose(F.Id("X"), J()))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "H is the submodule of actual k-linear maps X satisfying N X = X J. "
                    + "Equivalently it is the kernel of the Hom monodromy X -> N X-X J. "
                    + "It is not Hom(ker J,ker N)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("terminal-column-linear-equivalence"),
                DeclarationHandle.Create(Prefix + "terminalEquiv"),
                H("The final column determines the whole intertwiner"),
                StatementSource.FromAuthor(All(Base().Concat(new[] { Bv("X", Hom()) }).ToArray(),
                    Eq(C("underlying", C("apply", Equivalence(), F.Id("X"))),
                        C("apply", F.Id("X"), E(F.Id("n")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Terminal evaluation E maps H isomorphically onto K=ker(N^(n+1)). "
                    + "Its inverse sends v in K to the unique linear map with X ej=N^(n-j)v. "
                    + "Descending induction proves this reconstruction for every intertwiner. "
                    + "The boundary equation at e0 is exactly N^(n+1)v=0. This proves both "
                    + "surjectivity and injectivity, including when K is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graded-source-frobenius"),
                DeclarationHandle.Create(Prefix + "sourceFrobenius"),
                H("The source grading is invertible"),
                StatementSource.FromAuthor(All([
                    Bv("k", C("Field")), Bv("alpha", C("Units", F.Id("k"))),
                    Bv("c", C("Units", F.Id("k"))), Bv("n", C("Natural")),
                    Bv("j", C("Fin", C("succ", F.Id("n"))))],
                    Eq(C("apply", C("sourceFrobenius", F.Id("alpha"), F.Id("c"), F.Id("n")),
                            E(F.Id("j"))),
                        C("smul", Product(F.Id("alpha"), Power(F.Id("c"), F.Id("j"))),
                            E(F.Id("j")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "F is a linear equivalence: its inverse multiplies ej by (alpha c^j)^-1. "
                    + "Both parameters are units, so these formulas hold in arbitrary characteristic. "
                    + "The source covariance is J F = c F J."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("actual-hom-frobenius"),
                DeclarationHandle.Create(Prefix + "homFrobenius"),
                H("Frobenius acts before taking a polynomial"),
                StatementSource.FromAuthor(All(Parameters().Concat(new[] { Bv("X", Hom()) }).ToArray(),
                    Imp(Covariance(), Eq(C("underlying", C("apply", HomFrobenius(), F.Id("X"))),
                        Compose(F.Id("B"), Compose(F.Id("X"), C("inverse", SourceFrobenius()))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The operator Phi on H is the actual Hom action X -> B X F^-1. "
                    + "The two covariance identities imply that this map preserves H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("power-kernel-frobenius"),
                DeclarationHandle.Create(Prefix + "kernelFrobenius"),
                H("The target power kernel retains the final source weight"),
                StatementSource.FromAuthor(All(Parameters(), Imp(Covariance(),
                    Eq(KernelFrobenius(), C("smul", C("inverse", Product(F.Id("alpha"),
                        Power(F.Id("c"), F.Id("n")))), C("restrict", F.Id("B"), Kernel())))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The operator Psi is (alpha c^n)^-1 times B restricted to K. "
                    + "Repeated covariance gives N^m B=c^m B N^m, proving that B preserves K. "
                    + "The inverse final source eigenvalue is essential to the normalization."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cyclic-monodromy-frobenius-transport"),
                DeclarationHandle.Create(Prefix + "hom_frobenius_transport"),
                H("Terminal evaluation conjugates Frobenius and preserves the polynomial"),
                StatementSource.FromAuthor(All(Parameters(), Imp(Covariance(),
                    And(Eq(C("conjugate", Equivalence(), HomFrobenius()), KernelFrobenius()),
                        Imp(C("FiniteDimensional", F.Id("k"), F.Id("V")),
                            Eq(C("charpoly", HomFrobenius()), C("charpoly", KernelFrobenius()))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For v=X en, the final column of B X F^-1 is (alpha c^n)^-1 Bv. "
                        + "Thus E Phi E^-1=Psi as operators. Their characteristic polynomials "
                        + "agree by Mathlib's conjugacy invariance. Finite dimensionality is "
                        + "used for this polynomial clause; the reconstruction itself works "
                        + "in an arbitrary target vector space.")),
                    Paragraph(Text(
                        "For a centered block of length a=n+1 with parameter u, set "
                        + "alpha=u^(-n) and c=u^2. The transported operator is u^(-n)B on "
                        + "ker(N^a). If the target is another centered block of length b, "
                        + "a basis of this kernel would give eigenvalues u^(2r-a-b), "
                        + "1<=r<=min(a,b). The present theorem proves the kernel transport; "
                        + "it does not construct that target basis or prove the explicit product formula.")),
                    Paragraph(Text(
                        "This is algebraic preparation for Weil-Deligne local factors beyond "
                        + "finite-order Artin parameters. Inertia must still be imposed on the "
                        + "actual Hom monodromy kernel. Arithmetic realization, target-preserving "
                        + "theta norms, global one-sided prime estimates and auxiliary-zero control "
                        + "remain additional requirements. No Hecke, Dedekind or GL2 GRH conclusion "
                        + "follows from this conjugacy alone."))),
                DescribeRole.Theorem)),
        []));

    private static Formula.BoundVariable Bv(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Product(Formula a, Formula b) => C("mul", a, b);
    private static Formula Power(Formula a, Formula b) => C("pow", a, b);
    private static Formula Compose(Formula a, Formula b) => C("compose", a, b);
    private static Formula Source() => C("Function", C("Fin", C("succ", F.Id("n"))), F.Id("k"));
    private static Formula E(Formula j) => C("basis", F.Id("k"), F.Id("n"), j);
    private static Formula J() => C("jordan", F.Id("k"), F.Id("n"));
    private static Formula Hom() => C("homKernel", F.Id("N"), F.Id("n"));
    private static Formula Kernel() => C("kernel", Power(F.Id("N"), C("succ", F.Id("n"))));
    private static Formula Equivalence() => C("terminalEquiv", F.Id("N"), F.Id("n"));
    private static Formula SourceFrobenius() => C("sourceFrobenius", F.Id("alpha"), F.Id("c"), F.Id("n"));
    private static Formula HomFrobenius() => C("homFrobenius", F.Id("N"), F.Id("B"), F.Id("alpha"), F.Id("c"), F.Id("n"));
    private static Formula KernelFrobenius() => C("kernelFrobenius", F.Id("N"), F.Id("B"), F.Id("alpha"), F.Id("c"), F.Id("n"));
    private static Formula Covariance() => Eq(Compose(F.Id("N"), F.Id("B")), C("smul", F.Id("c"), Compose(F.Id("B"), F.Id("N"))));
    private static Formula.BoundVariable[] Base() => [
        Bv("k", C("Field")), Bv("V", C("VectorSpace", F.Id("k"))),
        Bv("N", C("End", F.Id("k"), F.Id("V"))), Bv("n", C("Natural")) ];
    private static Formula.BoundVariable[] Parameters() => [
        Bv("k", C("Field")), Bv("V", C("VectorSpace", F.Id("k"))),
        Bv("N", C("End", F.Id("k"), F.Id("V"))), Bv("B", C("End", F.Id("k"), F.Id("V"))),
        Bv("alpha", C("Units", F.Id("k"))), Bv("c", C("Units", F.Id("k"))), Bv("n", C("Natural")) ];
}
