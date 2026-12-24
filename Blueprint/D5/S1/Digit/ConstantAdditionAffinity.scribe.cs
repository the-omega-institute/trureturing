using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit;

internal sealed class ConstantAdditionAffinityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adding a constant modulo two to the n is affine over F2 exactly for multiples of two to the n minus two, and an XOR translation exactly for multiples of two to the n minus one.",
        H("Affinity of Adding a Constant to n-Bit Words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("constant-addition-affine-criterion"),
                DeclarationHandle.Create("D5/S1/Digit/ConstantAdditionAffinity.add_const_affine_iff"),
                H("Affinity criterion for adding a constant"),
                StatementSource.FromAuthor(AffineStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Words are n-bit vectors with addition modulo 2^n and bitwise XOR. A map T is affine over F2 "
                        + "exactly when the four-point XOR T(x) xor T(x xor u) xor T(x xor v) xor T(x xor u xor v) vanishes "
                        + "for all x, u, v; the theorem states the criterion in this form for every width n. For n at most 1, "
                        + "2^(n-2) is 1 under natural-number subtraction, so every constant qualifies.")),
                    Paragraph(Text(
                        "If 2^(n-2) divides c, write c = 2^(n-2) d with d below 4. Adding c leaves the low n-2 bits unchanged "
                        + "and adds d modulo 4 to the top two bits; XOR acts separately on both parts, the low parts cancel, and "
                        + "the top part is a check over the 256 cases of three two-bit words and d.")),
                    Paragraph(Text(
                        "Conversely write c = 2^k c' with c' odd. If 2^(n-2) does not divide c then k+3 is at most n. Take x = 0, "
                        + "u = 2^k, v = 2^(k+1). The four sums are 2^k (c'+j) for j = 0, 1, 2, 3 reduced modulo 2^n. Dividing by 2^k "
                        + "and reducing modulo 8, their XOR equals the XOR of c'+j modulo 8, which is 4 for every odd c'. So bit k+2 "
                        + "of the four-point XOR is set and the map is not affine."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-addition-xor-translation"),
                DeclarationHandle.Create("D5/S1/Digit/ConstantAdditionAffinity.add_const_eq_xor_iff"),
                H("When adding a constant is an XOR translation"),
                StatementSource.FromAuthor(TranslationStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If x + c = x xor e for all x, then x = 0 gives e = c and x = c gives 2c = 0 modulo 2^n, so 2^(n-1) "
                        + "divides c. Conversely, if c = 2^(n-1) d with d below 2, adding c keeps the low n-1 bits and adds d "
                        + "modulo 2 to the top bit, which is XOR with d at that bit; hence x + c = x xor c."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Xor(Formula a, Formula b) =>
        Seq(a, Sp, Operatorname, Grp(F.Id("xor")), Sp, b);

    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);

    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);

    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula Divides(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Divides, b);

    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, b);

    private static Formula Paren(Formula f) => Seq(Open, f, Close);

    private static Formula Words(Formula n) => Apply("BitVec", n);

    private static Formula AffineStatement()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var x = F.Id("x");
        var u = F.Id("u");
        var v = F.Id("v");
        var fourPoint = Xor(Xor(Xor(
            Paren(Add(x, c)),
            Paren(Add(Paren(Xor(x, u)), c))),
            Paren(Add(Paren(Xor(x, v)), c))),
            Paren(Add(Paren(Xor(Xor(x, u), v)), c)));
        var left = Seq(Open, Forall, Sp, x, Comma, u, Comma, v, Sp, InMacro, Sp, Words(n), Comma, Sp,
            Eq(fourPoint, D(0)), Close);
        var right = Divides(new Formula.Power(D(2), Paren(Sub(n, D(2)))), Apply("toNat", c));
        return Disp(Seq(Forall, Sp, n, Sp, InMacro, Sp, F.Id("N"), Comma, Sp, Forall, Sp, c, Sp, InMacro, Sp,
            Words(n), Comma, Sp, Iff(left, right)));
    }

    private static Formula TranslationStatement()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var e = F.Id("e");
        var x = F.Id("x");
        var left = Seq(Open, Exists, Sp, e, Sp, InMacro, Sp, Words(n), Comma, Sp, Forall, Sp, x, Sp, InMacro, Sp,
            Words(n), Comma, Sp, Eq(Add(x, c), Xor(x, e)), Close);
        var right = Divides(new Formula.Power(D(2), Paren(Sub(n, D(1)))), Apply("toNat", c));
        return Disp(Seq(Forall, Sp, n, Sp, InMacro, Sp, F.Id("N"), Comma, Sp, Forall, Sp, c, Sp, InMacro, Sp,
            Words(n), Comma, Sp, Iff(left, right)));
    }
}
