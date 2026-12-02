using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class MonodromyKernelFiltrationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/MonodromyKernelFiltration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Successive power kernels carry a canonical lowering map, whose inverse-scalar Frobenius covariance gives the primitive characteristic-polynomial recursion.",
        H("Primitive Frobenius factors from the monodromy filtration"),
        Blocks(
            Paragraph(Text(
                "Let k be any field, V a k-vector space, and N an endomorphism. For every "
                + "natural number s write K(N,s)=ker(N^s), so K(N,0)=0. The indices below "
                + "start at zero: G(N,r)=K(N,r+1)/K(N,r). In this quotient the denominator "
                + "means the inverse image of K(N,r) under the inclusion K(N,r+1) -> V. "
                + "Thus the carriers are actual nested submodule quotients.")),
            Describe.Lean(
                DescribeId.Create("successive-power-kernel-quotient"),
                DeclarationHandle.Create(Prefix + "gradedKernel"),
                H("The graded carrier uses adjacent power kernels"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("V", C("VectorSpace", F.Id("k"))),
                    B("N", End()), B("r", C("Nat"))],
                    Eq(G(F.Id("r")), C("quotient", K(Succ(F.Id("r"))),
                        C("comap", K(F.Id("r")), C("subtype", K(Succ(F.Id("r"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The notation G(N,r) denotes gradedKernel N r. A vector v in K(N,r+1) "
                    + "represents a class denoted class(G(N,r),v). This definition needs "
                    + "neither finite dimension nor nilpotence of N."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("frobenius-on-successive-power-kernels"),
                DeclarationHandle.Create(Prefix + "gradedFrobenius"),
                H("Covariance induces the graded Frobenius action"),
                StatementSource.FromAuthor(All(ActionVariables(), Imp(Covariance(), All([
                    B("v", K(Succ(F.Id("r"))))],
                    Eq(C("apply", Graded(F.Id("r")), Class(G(F.Id("r")), F.Id("v"))),
                        Class(G(F.Id("r")), C("apply", F.Id("B"), F.Id("v")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here c is a unit of k and N*B=c*(B*N). The notation g(N,B,c,r) "
                    + "denotes gradedFrobenius, and products of endomorphisms mean composition. "
                    + "Iterating covariance gives N^s*B=c^s*(B*N^s), hence B preserves every "
                    + "power kernel and its adjacent denominator. The induced action is "
                    + "therefore [v] -> [Bv]. The cyclic-source kernel action "
                    + "MonodromyHomKernel.kernelFrobenius has scalar (alpha*c^n)^-1; "
                    + "taking alpha=(c^n)^-1 makes it exactly B on K(N,n+1), which supplies "
                    + "power-kernel preservation here. The defining covariance proof is an explicit "
                    + "hypothesis in the displayed implication."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("canonical-lowering-on-graded-kernels"),
                DeclarationHandle.Create(Prefix + "lowering"),
                H("Monodromy lowers the graded index"),
                StatementSource.FromAuthor(All([
                    B("k", C("Field")), B("V", C("VectorSpace", F.Id("k"))),
                    B("N", End()), B("r", C("Nat")),
                    B("v", K(Succ(Succ(F.Id("r")))))],
                    Eq(C("apply", Lowering(), Class(G(Succ(F.Id("r"))), F.Id("v"))),
                        Class(G(F.Id("r")), C("apply", F.Id("N"), F.Id("v")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The map nu(N,r)=lowering N r sends G(N,r+1) to G(N,r). It is "
                    + "well-defined because N maps K(N,r+2) into K(N,r+1) and K(N,r+1) "
                    + "into K(N,r). If Nv belongs to K(N,r), then N^(r+1)v=0, so v "
                    + "belongs to K(N,r+1). This representative test proves injectivity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("primitive-quotient-frobenius-action"),
                DeclarationHandle.Create(Prefix + "primitiveFrobenius"),
                H("The primitive action retains the quotient by the lowering image"),
                StatementSource.FromAuthor(All(ActionVariables(), Imp(Covariance(), All([
                    B("x", G(F.Id("r")))],
                    Eq(C("apply", Primitive(), Class(P(), F.Id("x"))),
                        Class(P(), C("apply", Graded(F.Id("r")), F.Id("x")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write P(N,r)=G(N,r)/range(nu(N,r)) and let p(N,B,c,r) denote "
                    + "primitiveFrobenius. These are the primitive quotient and its actual "
                    + "induced B-action. Covariance gives g(N,B,c,r)*nu(N,r)="
                    + "nu(N,r)*(c^-1*g(N,B,c,r+1)), so the lowering image is stable. "
                    + "No Frobenius-equivariant splitting is required."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("graded-primitive-characteristic-polynomial-recursion"),
                DeclarationHandle.Create(Prefix + "graded_charpoly_recursion"),
                H("The next graded piece contributes with the inverse scalar"),
                StatementSource.FromAuthor(All(ActionVariables(),
                    Imp(C("FiniteDimensional", F.Id("k"), F.Id("V")),
                        Imp(Covariance(), And(C("Injective", Lowering()),
                            And(Eq(C("comp", Graded(F.Id("r")), Lowering()),
                                    C("comp", Lowering(), ScaledNext())),
                                Eq(Charpoly(Graded(F.Id("r"))),
                                    C("mul", Charpoly(ScaledNext()), Charpoly(Primitive()))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For finite-dimensional V, the displayed three conclusions hold "
                        + "for every natural r: nu(N,r) is injective, its covariance scalar "
                        + "is c^-1, and the characteristic polynomial of g(N,B,c,r) is the "
                        + "product of the characteristic polynomials of c^-1*g(N,B,c,r+1) "
                        + "and p(N,B,c,r). Scaling occurs on the endomorphism itself; the "
                        + "formula does not replace it by an unweighted variable substitution.")),
                    Paragraph(Text(
                        "Choose a basis of the stable lowering image and a basis of its "
                        + "quotient, and lift the latter basis to G(N,r). The resulting matrix "
                        + "is upper triangular in two blocks. Its off-diagonal block can be "
                        + "nonzero, so this determinant factorization also applies to nonsplit "
                        + "Frobenius extensions. Injective lowering identifies the first "
                        + "diagonal block with c^-1 times the next graded action; the second "
                        + "is the primitive quotient action.")),
                    Paragraph(Text(
                        "Nilpotence of N and invertibility of B are not assumed, and arbitrary "
                        + "characteristic is allowed. Zero-dimensional pieces contribute the "
                        + "constant polynomial 1. For a unit q and invertible geometric Frobenius B satisfying "
                        + "B*N*B^-1=q^-1*N, the covariance parameter in this statement is c=q. "
                        + "Iterating the recursion, passing to finite inertia invariants, and global "
                        + "theta-lift or prime-sum estimates require additional arguments."))),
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
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula End() => C("End", F.Id("k"), F.Id("V"));
    private static Formula Succ(Formula r) => C("succ", r);
    private static Formula K(Formula r) => C("K", F.Id("N"), r);
    private static Formula G(Formula r) => C("G", F.Id("N"), r);
    private static Formula Lowering() => C("nu", F.Id("N"), F.Id("r"));
    private static Formula P() => C("quotient", G(F.Id("r")), C("range", Lowering()));
    private static Formula Class(Formula quotient, Formula v) => C("class", quotient, v);
    private static Formula Graded(Formula r) =>
        C("g", F.Id("N"), F.Id("B"), F.Id("c"), r);
    private static Formula Primitive() =>
        C("p", F.Id("N"), F.Id("B"), F.Id("c"), F.Id("r"));
    private static Formula ScaledNext() =>
        C("smul", C("inv", F.Id("c")), Graded(Succ(F.Id("r"))));
    private static Formula Charpoly(Formula f) => C("charpoly", f);
    private static Formula Covariance() =>
        Eq(C("comp", F.Id("N"), F.Id("B")),
            C("smul", F.Id("c"), C("comp", F.Id("B"), F.Id("N"))));
    private static Formula.BoundVariable[] ActionVariables() => [
        B("k", C("Field")), B("V", C("VectorSpace", F.Id("k"))),
        B("N", End()), B("B", End()), B("c", C("Units", F.Id("k"))),
        B("r", C("Nat"))];
}
