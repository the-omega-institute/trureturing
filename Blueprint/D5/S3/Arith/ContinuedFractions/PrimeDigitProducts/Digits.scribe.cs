using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitDigitsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var x = F.Id("x");
        var w = F.Id("w");
        var a = F.Id("a");
        var scale = Seq(F.Id("A"), Open, n, Close);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Prime-selected digits and cylinders",
            H("Prime-selected digits and cylinders"),
            Blocks(
                Describe.Lean(DescribeId.Create("law-scale"), DeclarationHandle.Create(Module + ".lawScale"),
                    H("Reference scale"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, n, InMacro, Sp, Naturals, Comma, Sp,
                        Open, D(3), Le, Sp, n, Implies, Sp, scale, Eq, Sp,
                            n, Open, Log, Sp, Log, Sp, n, Close, Caret, D(2), Close,
                        Land, Sp, Open, n, Lt, Sp, D(3), Implies, Sp, scale, Eq, Sp, D(1), Close))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The argument n is a natural number. The logarithms and the product are evaluated in the reals."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("law-scale-pos"), DeclarationHandle.Create(Module + ".lawScale_pos"),
                    H("Positive reference scale"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, n, InMacro, Sp, Naturals, Comma, Sp, D(0), Lt, Sp, scale))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The bound log n > 1 for n at least 3 makes the squared logarithm strictly positive."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("mem-cylinder-iff"), DeclarationHandle.Create(Module + ".mem_cylinder_iff"),
                    H("Cylinder membership"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, w, Comma, Sp, Open, Forall, Sp, a, InMacro, Sp, w, Comma,
                    Sp, D(0), Lt, Sp, a, Close, Implies, Sp, Forall, Sp, x, InMacro, Sp, Reals, Comma,
                    Sp, Open, x, InMacro, Sp, Call("Cylinder", w), Iff, Sp, Call("Matches", w, x), Close))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Cylinder(w) is the image of (0, 1) under the word of inverse branches. Matches(w, x) checks the raw digits and requires every intermediate point, including the final tail, to lie in (0, 1)."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("unit-lebesgue-eq-irrational-restriction"), DeclarationHandle.Create(Module + ".unitLebesgue_eq_irrational_restriction"),
                    H("The irrational restriction"),
                    StatementSource.FromAuthor(Disp(Seq(Mu, Eq, Sp, Call("Restrict", F.Id("Volume"), Seq(OpenBrace, x, Bar, Sp,
                    D(0), Lt, Sp, x, Lt, Sp, D(1), Land, Sp, Call("Irrational", x), CloseBrace))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Here μ is real Lebesgue measure restricted to the open unit interval. The rational points removed by the second restriction have measure zero."))),
                    DescribeRole.Theorem))));
    }
}
