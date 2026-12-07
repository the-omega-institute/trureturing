using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class CubicHeisenbergPairingDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula C(string s, params Formula[] a) => Call(s, a);
    private static Formula Paren(Formula a) => Seq(Open, a, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula All(string s, Formula t, Formula b) =>
        Seq(Forall, Sp, Paren(Seq(V(s), Sp, Colon, Sp, t)), Comma, Sp, b);
    private static Formula Some(string s, Formula t, Formula b) =>
        Seq(Exists, Sp, Paren(Seq(V(s), Sp, Colon, Sp, t)), Comma, Sp, b);
    private static Formula And(params Formula[] a) =>
        Seq([.. a.SelectMany((x, i) => i == 0 ? new[] { Paren(x) } : new[] { Sp, Land, Sp, Paren(x) })]);

    public DocumentDefinition Create()
    {
        var l = V("L"); var qtype = V("Q");
        var x = V("x"); var y = V("y"); var a = V("a"); var b = V("b");
        var q = V("q"); var r = V("r"); var zero = D(0);
        Formula Delta(Formula z) => C("D", z);
        Formula Adj(Formula z) => C("Dstar", z);
        Formula G(Formula z) => C("g", z);
        Formula Pair(Formula z, Formula w) => C("c", z, w);
        Formula Quot(Formula z, Formula w) => C("beta", z, w);
        Formula Scale(Formula n, Formula z) => C("smul", n, z);
        var statement = And(
            All("x", l, And(Eq(Adj(Delta(x)), Scale(D(3), x)),
                Eq(Delta(Adj(x)), Scale(D(3), x)), Eq(Delta(Delta(x)), Scale(Seq(Minus, D(3)), G(x))))),
            All("x", l, All("y", l, Eq(Pair(x, y), C("mod3",
                Add(C("B", G(x), y), C("mul", D(2), C("B", G(G(x)), y))))))),
            All("x", l, All("y", l, Eq(Add(Pair(x, y), Pair(y, x)), zero))),
            All("x", l, Eq(Pair(x, x), zero)),
            All("x", l, new Formula.Logic(Paren(All("y", l, Eq(Pair(x, y), zero))),
                FormulaLogicOperator.Iff, Seq(x, Sp, InMacro, Sp, C("range", V("D"))))),
            All("x", l, All("y", l, All("a", l, All("b", l,
                Eq(Pair(Add(x, Delta(a)), Add(y, Delta(b))), Pair(x, y)))))),
            All("q", qtype, Eq(Scale(D(3), q), zero)),
            All("x", l, All("y", l, Eq(Quot(C("pi", x), C("pi", y)), Pair(x, y)))),
            All("q", qtype, Eq(Quot(q, q), zero)),
            All("q", qtype, new Formula.Logic(Paren(All("r", qtype, Eq(Quot(q, r), zero))),
                FormulaLogicOperator.Implies, Eq(q, zero))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Integral cubic isometries determine ternary Heisenberg commutator pairings.",
            H("The native cubic coinvariant pairing"),
            Blocks(
                Paragraph(Text("Let L be a torsion-free integer module, B a symmetric integral bilinear form, "
                    + "and g an invertible integral linear isometry satisfying x+g(x)+g(g(x))=0 for every x. "
                    + "Assume perfectness modulo three in the exact integral sense: if every B(x,y) is divisible "
                    + "by three, then x=3z for some z in L. Set D=1-g, Dstar=1-g² and Q=L/range(D); pi is "
                    + "the quotient projection. Set c(x,y)=B(Dx,y) modulo three. The native map beta on Q×Q "
                    + "takes values in ZMod 3 and is integer bilinear.")),
                Describe.Lean(DescribeId.Create("cubic-integral-duality-mod-three"),
                    DeclarationHandle.Create("D5/S3/QuadraticForms/CubicHeisenbergPairing.perfect_mod_three_of_unimodular"),
                    H("Integral duality supplies perfectness modulo three"),
                    StatementSource.FromAuthor(Disp(new Formula.Logic(C("Bijective", V("B")),
                        FormulaLogicOperator.Implies, All("x", l,
                            new Formula.Logic(Paren(All("y", l, C("divides", D(3), C("B", x, y)))),
                                FormulaLogicOperator.Implies, Some("z", l, Eq(x, Scale(D(3), V("z"))))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Here bijectivity means that x maps bijectively to the integral "
                        + "linear functional y↦B(x,y) in Hom(L,Z). When all these values are multiples of "
                        + "three, their quotients by three form an integral linear functional. Integral "
                        + "duality represents it by z, and injectivity gives x=3z. This uses no chosen basis "
                        + "and no cubic isometry."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("cubic-native-heisenberg-pairing"),
                    DeclarationHandle.Create("D5/S3/QuadraticForms/CubicHeisenbergPairing.native_bridge"),
                    H("Descent, exact radical and nondegeneracy"),
                    StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("The adjoint identities give descent in both variables and annihilate "
                            + "the quotient by three. Symmetry and the cubic orbit sum give skew symmetry modulo "
                            + "three; since two is invertible there, the pairing is alternating. A vector in the "
                            + "radical has Dx=3z by perfectness. Applying Dstar and cancelling three gives "
                            + "x=Dstar(z)=D(z+g(z)), proving the exact radical identity and quotient nondegeneracy. "
                            + "For the positive cube root of unity zeta, the Bakalov–Kac commutator "
                            + "in equations (4.43) and (4.44) is zeta raised to the negative of this "
                            + "ternary pairing.")),
                        Paragraph(Text("This theorem constructs a conditional native paired quotient. It does "
                            + "not construct the actual fixed-point-free cubic Leech isometry, a central-extension "
                            + "ground representation, or the original four-coupon sewing. No quotient cardinality "
                            + "or finite-rank hypothesis is asserted."))), DescribeRole.Theorem))));
    }
}
