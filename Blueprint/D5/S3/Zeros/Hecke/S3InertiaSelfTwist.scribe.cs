using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class S3InertiaSelfTwistDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/S3InertiaSelfTwist.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The standard S3 representation and its sign twist have identical Frobenius characteristic polynomials on inertia invariants.",
        H("Sign self-twists preserve ramified local factors"),
        Blocks(
            Paragraph(Text(
                "Let rho be the rational standard representation of S3 on the augmentation basis "
                + "e0-e2, e1-e2. Write epsilon for the sign character embedded in Q. The matrix "
                + "J = [[1,2],[-2,-1]] satisfies J rho(s) = epsilon(s) rho(s) J for every s. "
                + "Since J squared is -3 times the identity, its inverse is -J/3.")),
            Describe.Lean(
                DescribeId.Create("rational-standard-sign-twist"),
                DeclarationHandle.Create(Prefix + "signTwist"),
                H("The sign twist multiplies the actual standard action"),
                StatementSource.FromAuthor(All([B("s", S())],
                    Eq(C("sigma", F.Id("s")),
                        C("smul", C("epsilon", F.Id("s")), C("rho", F.Id("s")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The scalar epsilon(s) is the integer unit sign(s), cast through Z into Q. "
                    + "The scalar and the standard action are multiplicative, so sigma is a representation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalizer-action-on-inertia-invariants"),
                DeclarationHandle.Create(Prefix + "inertiaFrobenius"),
                H("An element normalizing the inertia image acts on inertia invariants"),
                StatementSource.FromAuthor(All([
                    B("G", C("Group")), B("r", C("Representation", Q(), S(), V())),
                    B("pi", C("Hom", F.Id("G"), S())),
                    B("I", C("Subgroup", F.Id("G"))), B("phi", F.Id("G"))],
                    Imp(NormalizesImage(),
                        All([B("v", C("Inv", C("compose", F.Id("r"), F.Id("pi")), F.Id("I")))],
                            Eq(C("Frob", F.Id("r"), F.Id("pi"), F.Id("I"), F.Id("phi"), F.Id("v")),
                                C("act", F.Id("r"), C("pi", F.Id("phi")), F.Id("v"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here Inv(r composed with pi,I) is Mathlib's invariant submodule of the "
                    + "restriction of the pullback action to I. The group G and its subgroup I "
                    + "are arbitrary. The hypothesis says that pi(phi) normalizes pi(I); it "
                    + "does not require phi to normalize I. For each i in I, the conjugate "
                    + "pi(phi)^-1 pi(i) pi(phi) is pi(j) for some j in I. This proves that "
                    + "r(pi(phi)) preserves the invariant subspace, defining Frob(r,pi,I,phi)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ramified-s3-frobenius-characteristic-polynomial"),
                DeclarationHandle.Create(Prefix + "inertia_frobenius_charpoly_eq"),
                H("The two inertia Frobenius characteristic polynomials agree"),
                StatementSource.FromAuthor(All([
                    B("G", C("Group")), B("pi", C("Hom", F.Id("G"), S())),
                    B("I", C("Subgroup", F.Id("G"))), B("phi", F.Id("G"))],
                    Imp(NormalizesImage(),
                        Eq(Characteristic("rho"), Characteristic("sigma"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The map pi is any group homomorphism G -> S3. Neither pi nor the inertia "
                        + "action is required to be surjective or trivial. The map J restricts to "
                        + "an isomorphism from Inv(rho composed with pi,I) to Inv(sigma composed "
                        + "with pi,I): sigma(pi(i)) Jv = J rho(pi(i))v = Jv. Its inverse gives "
                        + "surjectivity, including when the invariant spaces have dimension zero. "
                        + "The same identity for phi conjugates the two restricted Frobenius "
                        + "endomorphisms. Their characteristic polynomials agree by conjugacy invariance.")),
                    Paragraph(Text(
                        "When G, I and phi are realized as decomposition, inertia and Frobenius "
                        + "data of an S3 Artin representation, this conjugacy preserves the full "
                        + "local determinant factor det(1-T Frob), including ramified primes. "
                        + "The invariant subspaces themselves may differ: for the transposition swapping 0 and 1, "
                        + "the ordinary invariant line is Q(1,1), whereas the sign-twisted line "
                        + "is Q(1,-1). Multiplication by a totalized ramified Dirichlet value "
                        + "does not represent this change of invariant subspace.")),
                    Paragraph(Text(
                        "The Artin interpretation is classical; see Kedlaya, Notes on analytic "
                        + "number theory, Section 22.2, https://kskedlaya.org/ant/chap-artin.html. "
                        + "A number-field realization and the analytic theta-lift and prime-sum "
                        + "estimates remain separate obligations. The self-twist cannot be "
                        + "distinguished by its full local Euler factors, and no zero-location "
                        + "or beyond-Dirichlet GRH conclusion follows from this algebraic equality."))),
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
    private static Formula Q() => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula S() => C("Perm", C("Fin", D(3)));
    private static Formula V() => C("Function", C("Fin", D(2)), Q());
    private static Formula NormalizesImage() =>
        C("normalizes", C("pi", F.Id("phi")), C("image", F.Id("pi"), F.Id("I")));
    private static Formula Characteristic(string representation) =>
        C("charpoly", C("Frob", F.Id(representation), F.Id("pi"), F.Id("I"), F.Id("phi")));
}
