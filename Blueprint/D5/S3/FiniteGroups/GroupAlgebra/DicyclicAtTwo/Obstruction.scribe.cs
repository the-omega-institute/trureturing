using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo;

internal sealed class ObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/johnstonrumynin2026roggenkamp");

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Name(string name) =>
        Seq(name.Split('.').Select(DefinitionDsl.Id).SelectMany((part, index) =>
            index == 0 ? new[] { part } : new[] { Dot, part }).ToArray());

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Name(name), [.. arguments]);

    private static DocumentBlock Mirror(string name, string title, Formula formula, string explanation,
        DescribeRole role = DescribeRole.Definition, bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("dic12-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(DefinitionDsl.Text(explanation))), role);

    private static Formula Dic => DefinitionDsl.Id("Dic12");
    private static Formula Ring => DefinitionDsl.Id("R");
    private static Formula A => DefinitionDsl.Id("a");
    private static Formula B => DefinitionDsl.Id("b");
    private static Formula Z => DefinitionDsl.Id("z");
    private static Formula G => DefinitionDsl.Id("g");
    private static Formula C => Call("cubicNorm", Ring);
    private static Formula Rats => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Local => DefinitionDsl.Id("LocalTwo");
    private static Formula Residue => DefinitionDsl.Id("Residue");
    private static Formula ResidueRing => DefinitionDsl.Id("ResidueGroupRing");
    private static Formula Power(Formula term, byte exponent) => Seq(term, Caret, Grp(D(exponent)));
    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(variable, Colon, Sp, domain)), Comma, Sp, body);

    private static Formula SemiperfectFormula()
    {
        var quotient = Parenthesized(Seq(Ring, Slash, Call("Ring.jacobson", Ring)));
        var e = F.Id("e");
        var x = F.Id("x");
        var lift = Seq(Exists, Sp, Parenthesized(Seq(x, Colon, Sp, Ring)), Comma, Sp,
            Call("IsIdempotentElem", x), Sp, Land, Sp,
            Equal(Call("Ideal.Quotient.mk", Call("Ring.jacobson", Ring), x), e));
        return new Formula.Logic(Call("Semiperfect", Ring), FormulaLogicOperator.Iff,
            Parenthesized(Seq(Call("IsSemisimpleRing", quotient), Sp, Land, Sp,
                Parenthesized(All(e, quotient, Seq(Call("IsIdempotentElem", e), Sp, Implies, Sp, lift))))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The localization at two of the dicyclic group algebra is nonsemiperfect.",
        H("The dicyclic group algebra at two"),
        Blocks(
            Mirror("Dic12", "The group", Equal(Dic, Call("QuaternionGroup", D(3))),
                "Mathlib's generalized quaternion group at parameter three has order twelve."),
            Mirror("a", "The cubic generator", Equal(A, Call("QuaternionGroup.a", D(2))),
                "The index is taken in ZMod 6."),
            Mirror("b", "The order-four generator", Equal(B, Call("QuaternionGroup.xa", D(0))),
                "The index is taken in ZMod 6."),
            Mirror("z", "The central involution", Equal(Z, Call("QuaternionGroup.a", D(3))),
                "The index is taken in ZMod 6."),
            Mirror("dic12_relations", "Relations of the generators",
                Seq(Equal(Call("Fintype.card", Dic), D(1,2)), Sp, Land, Sp,
                    Equal(Power(A, 3), D(1)), Sp, Land, Sp, Equal(Power(B, 2), Z), Sp, Land, Sp,
                    Equal(Power(Z, 2), D(1)), Sp, Land, Sp, Equal(Multiply(B, A), Multiply(Parenthesized(Multiply(A, A)), B))),
                "These five identities fix the order of the group and the action of b on the cubic generator.",
                DescribeRole.Theorem),
            Mirror("Residue", "The residue field", Equal(Residue, Call("ZMod", D(2))),
                "The coefficients are integers modulo two."),
            Mirror("ResidueGroupRing", "The residue group algebra",
                Equal(ResidueRing, Call("MonoidAlgebra", Residue, Dic)),
                "The monoid algebra uses the multiplication of the dicyclic group."),
            Mirror("groupBasis", "Residue group element",
                All(G, Dic, Equal(Call("groupBasis", G), Call("MonoidAlgebra.of", Residue, Dic, G))),
                "The element g has coefficient one at g and zero at every other group element."),
            Mirror("cubicNorm", "The cubic norm element",
                Equal(C, Add(Add(D(1), Call("MonoidAlgebra.of", Ring, Dic, A)),
                    Call("MonoidAlgebra.of", Ring, Dic, Multiply(A, A)))),
                "The coefficient type R is any semiring."),
            Mirror("cubicSum", "The residue cubic norm",
                Equal(DefinitionDsl.Id("cubicSum"), Call("cubicNorm", Residue)),
                "This specializes the cubic norm to residue coefficients."),
            Mirror("z_commutes", "Centrality of the involution",
                All(G, Dic, Equal(Multiply(Z, G), Multiply(G, Z))),
                "The centrality identity holds for every group element.", DescribeRole.Theorem),
            Mirror("cubicNorm_central", "Centrality of the cubic norm",
                All(F.Id("x"), Call("MonoidAlgebra", Ring, Dic),
                    Equal(Multiply(C, F.Id("x")), Multiply(F.Id("x"), C))),
                "The coefficient type R is any commutative semiring. Conjugation permutes the two nonidentity cubic terms.",
                DescribeRole.Theorem),
            Mirror("cubicNorm_mul_self", "The square of the cubic norm",
                Equal(Multiply(C, C), Seq(Parenthesized(Seq(D(3), Colon, Sp, Ring)), Sp, Cdot, Sp, C)),
                "The coefficient type R is any commutative ring. The dot on the right denotes scalar multiplication.",
                DescribeRole.Theorem),
            Mirror("primeTwo", "The ideal at two",
                Equal(DefinitionDsl.Id("primeTwo"), Call("Ideal.span", Seq(OpenBrace, D(2), CloseBrace))),
                "The singleton generator is the integer two."),
            Mirror("instIsPrimeIntPrimeTwo", "Primality of the ideal",
                Call("Ideal.IsPrime", DefinitionDsl.Id("primeTwo")), "The ideal generated by two is prime in the integers."),
            Mirror("LocalTwo", "Localization at two",
                Equal(Local, Call("Localization.AtPrime", DefinitionDsl.Id("primeTwo"))),
                "The denominators are the odd integers."),
            Mirror("localTwoToRat", "The fraction map",
                Seq(DefinitionDsl.Id("localTwoToRat"), Colon, Sp, Local, Sp, Rightarrow, Sp, Rats),
                "The ring homomorphism sends the fraction represented by integers x and y with y odd to x divided by y in the rationals."),
            Mirror("localTwoResidue", "The residue map",
                Seq(DefinitionDsl.Id("localTwoResidue"), Colon, Sp, Local, Sp, Rightarrow, Sp, Residue),
                "The ring homomorphism sends the fraction represented by x and odd y to the residue of x times the inverse of the residue of y."),
            Mirror("Semiperfect", "Semiperfectness",
                SemiperfectFormula(),
                "For a ring R, the Jacobson quotient must be semisimple. Every idempotent of that quotient must be the image of an idempotent of R.",
                fromLiterature: true),
            Mirror("nonsemiperfectClaim", "Semiperfectness at two",
                Equal(DefinitionDsl.Id("nonsemiperfectClaim"), Call("Semiperfect", Call("MonoidAlgebra", Local, Dic))),
                "This is the proposition asserted for the dicyclic group algebra over the localization at two."),
            Describe.Lean(
            DescribeId.Create("dic12-nonsemiperfect"),
            DeclarationHandle.Create(Prefix + "dic12_not_semiperfect"),
            H("Failure of semiperfectness"),
            StatementSource.FromAuthor(Disp(new Formula.Not(DefinitionDsl.Call("Semiperfect",
                    DefinitionDsl.Call("MonoidAlgebra", DefinitionDsl.Id("LocalTwo"), DefinitionDsl.Id("Dic12")))))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(
                "Let G be the dicyclic group of order twelve, with generators a and b of orders three and four. "
                + "Write z for the central involution b squared. The claim under negation is semiperfectness "
                + "of the group algebra over the localization of the integers at two. Its meaning is that the "
                + "Jacobson quotient is semisimple and every idempotent in that quotient lifts.")),
                Paragraph(DefinitionDsl.Text(
                "Coefficient reduction reflects units by applying the determinant criterion to the left "
                + "regular action. Its kernel lies in the Jacobson radical. Idempotents congruent modulo a "
                + "Jacobson radical are conjugate by a unit, so semiperfectness would lift every residue "
                + "idempotent. The concrete residue idempotent has coefficients one at the identity and zero "
                + "at z. After removing the trivial cubic block and projecting to the negative z eigenspace, "
                + "a rational lift would have dimension divisible by four. The determinant of the "
                + "conjugate-linear action of b gives this divisibility. The regular trace transfers it to "
                + "a coefficient congruence incompatible with those two residue coefficients."))),
            DescribeRole.Theorem))));
}
