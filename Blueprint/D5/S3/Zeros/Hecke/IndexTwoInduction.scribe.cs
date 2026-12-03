using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class IndexTwoInductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/IndexTwoInduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual index-two induction has a two-coset polynomial formula with its unrestricted square parameter.",
        H("Two cosets and the full local polynomial"),
        Blocks(
            Paragraph(Text(
                "Let k be any commutative ring, G any group, H a subgroup of index two, "
                + "c an element outside H and chi:H->k^units a character. The group may be infinite. "
                + "The index implies c^2 belongs to H; put delta=chi(c^2). This unit need not "
                + "equal its inverse. There is no assumption on the characteristic or semisimplicity.")),
            Describe.Lean(
                DescribeId.Create("scalar-character-action"),
                DeclarationHandle.Create(Prefix + "scalarCharacter"),
                H("The scalar character representation"),
                StatementSource.FromAuthor(ScalarAction()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The scalar H-action on k sends x to chi(h)*x. Multiplicativity of "
                    + "chi gives the representation laws."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("two-coset-coinduced-coordinates"),
                DeclarationHandle.Create(Prefix + "coindCoordinates"),
                H("Two evaluations reconstruct a covariant function"),
                StatementSource.FromAuthor(Coordinates(false)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The coinduced module consists of functions f:G->k satisfying "
                    + "f(h*g)=chi(h)*f(g). Evaluation f -> (f(1),f(c)) is a linear equivalence. "
                    + "Its inverse sends (u,v) to chi(g)*u for g in H and to chi(g*c^-1)*v "
                    + "otherwise. The scalar action and this coinduced equivalence already hold "
                    + "over a commutative semiring. In the second case g*c^-1 belongs to H. Multiplying g "
                    + "on the left by an element of H preserves the branch and proves covariance. "
                    + "Covariance also proves the reconstruction identity for every g."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("actual-induced-two-coset-coordinates"),
                DeclarationHandle.Create(Prefix + "inducedCoordinates"),
                H("Coordinates on actual induction"),
                StatementSource.FromAuthor(Coordinates(true)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Compose the canonical finite-index induction/coinduction equivalence with "
                    + "the two evaluations. This identifies Mathlib's actual IndV quotient with "
                    + "k^2. In its convention, [h*g,chi(h)*x]=[g,x] and r.[g,x]=[g*r^-1,x]. "
                    + "No averaging or division by the index occurs. In particular the induced "
                    + "module is finite free with a basis indexed by Fin 2; its rank is two when k "
                    + "is nonzero."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("actual-induced-coset-characteristic-polynomial"),
                DeclarationHandle.Create(Prefix + "induced_coset_charpoly"),
                H("The full coset polynomial retains chi(c squared)"),
                StatementSource.FromAuthor(CosetPolynomial()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Right translation gives (c.f)(1)=f(c) and (c.f)(c)=f(c^2)=delta*f(1). "
                        + "Thus the actual induced action is conjugate to [[0,1],[delta,0]]. "
                        + "Its characteristic polynomial is X^2-C(delta). Equivalently its "
                        + "determinant polynomial is det(1-T*rho(c))=1-delta*T^2. The displayed "
                        + "characteristic polynomial uses the finite-free structure supplied by "
                        + "the coordinate equivalence, so no additional freeness hypothesis is assumed.")),
                    Paragraph(Text(
                        "Evaluation at (1,c^-1) instead gives the conjugate matrix [[0,delta],[1,0]]. "
                        + "Multiplication by diag(1,delta) sends coordinates (f(1),f(c^-1)) to "
                        + "(f(1),f(c)). In characteristic two delta=1 "
                        + "permits a nonsemisimple swap, while the polynomial identity still holds. "
                        + "The first trace vanishes for every delta and therefore cannot recover "
                        + "this square parameter.")),
                    Paragraph(Text(
                        "This is classical index-two representation theory and supplies an algebraic "
                        + "two-cycle factor. Identifying c with arithmetic Frobenius, taking the actual "
                        + "inertia-fixed Hom space, and matching split, inert and ramified Hecke Euler "
                        + "factors require additional arguments. No Hecke or Dedekind Riemann hypothesis, "
                        + "theta norm identity or one-sided prime estimate follows from this calculation."))),
                DescribeRole.Theorem)), []));

    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula.BoundVariable B(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula Character() =>
        C("Hom", F.Id("H"), C("Units", F.Id("k")));
    private static Formula Conditions() =>
        new Formula.Logic(Eq(C("index", F.Id("H")), D(2)), FormulaLogicOperator.And,
            C("notMem", F.Id("c"), F.Id("H")));
    private static Formula ScalarAction() => All([
        B("k", C("CommSemiring")), B("G", C("Group")),
        B("H", C("Subgroup", F.Id("G"))), B("chi", Character()),
        B("h", F.Id("H")), B("x", F.Id("k"))],
        Eq(C("apply", C("scalarCharacter", F.Id("chi")), F.Id("h"), F.Id("x")),
            C("mul", C("chi", F.Id("h")), F.Id("x"))));
    private static Formula Coordinates(bool induced)
    {
        Formula f = F.Id("f");
        Formula evaluated = induced ? C("indCoindIso", F.Id("chi"), f) : f;
        return All([
            B("k", C(induced ? "CommRing" : "CommSemiring")), B("G", C("Group")),
            B("H", C("Subgroup", F.Id("G"))), B("c", F.Id("G")),
            B("chi", Character()), B("f", C(induced ? "Ind" : "Coind", F.Id("H"), F.Id("chi")))],
            new Formula.Logic(Conditions(), FormulaLogicOperator.Implies,
                Eq(C(induced ? "inducedCoordinates" : "coindCoordinates",
                        F.Id("H"), F.Id("c"), F.Id("chi"), f),
                    C("pair", C("apply", evaluated, D(1)), C("apply", evaluated, F.Id("c"))))));
    }
    private static Formula CosetPolynomial() =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [
            new(FormulaIdentifier.Create("k"), C("CommRing")),
            new(FormulaIdentifier.Create("G"), C("Group")),
            new(FormulaIdentifier.Create("H"), C("Subgroup", F.Id("G"))),
            new(FormulaIdentifier.Create("c"), F.Id("G")),
            new(FormulaIdentifier.Create("chi"), C("Hom", F.Id("H"), C("Units", F.Id("k"))))],
            new Formula.Logic(
                new Formula.Logic(Eq(C("index", F.Id("H")), D(2)), FormulaLogicOperator.And,
                    C("notMem", F.Id("c"), F.Id("H"))),
                FormulaLogicOperator.Implies,
                Eq(C("charpoly", C("IndAction", F.Id("chi"), F.Id("c"))),
                    C("sub", C("pow", C("X"), D(2)),
                        C("C", C("chi", C("pow", F.Id("c"), D(2))))))));
}
