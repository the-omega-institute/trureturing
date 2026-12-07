using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DigitGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).",
        H("Decimal decade and significand"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-cell"),
                DeclarationHandle.Create(Module + ".cell"),
                H("Half-open digit cell"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("Z")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("cell"))), [F.Id("d"), F.Id("j")]), Sp, Eq, Sp,
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("Ico"))), [Seq(F.Id("d"), Sp, Cdot, Sp, new
                    Formula.Power(D(1, 0), F.Id("j"))), Seq(Parenthesized(Seq(F.Id("d"), Sp, Plus, Sp, D(1))), Sp,
                    Cdot, Sp, new Formula.Power(D(1, 0), F.Id("j")))]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoints are real, with the natural digit cast before addition, and the power has an integer exponent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-digitset"),
                DeclarationHandle.Create(Module + ".digitSet"),
                H("Union of digit cells"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("digitSet"))), [F.Id("d")]), Sp, Eq, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("iUnion"))), [Parenthesized(Seq(F.Id("j"),
                    Sp, Colon, Sp, Seq(Mathbb, Grp(F.Id("Z"))), Sp, Mapsto, Sp, new Formula.Apply(Seq(Operatorname,
                    Grp(F.Id("cell"))), [F.Id("d"), F.Id("j")])))]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The union includes all integer decades."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-weight"),
                DeclarationHandle.Create(Module + ".weight"),
                H("Indicator of the digit set"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("z"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"), F.Id("z")]), Sp, Eq,
                    Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("z"), Sp, InMacro, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("digitSet"))), [F.Id("d")])), D(1), D(0)]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The indicator takes real values zero and one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-k"),
                DeclarationHandle.Create(Module + ".K"),
                H("Natural decade index"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("K"), [F.Id("N")]), Sp, Eq, Sp, Seq(Lfloor, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Real"), Dot, F.Id("logb")))), [D(1, 0),
                    F.Id("N")]), Rfloor, Underscore, Grp(Seq(Mathbb, Grp(F.Id("N"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The natural floor agrees with the integer floor when N is at least one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-eta"),
                DeclarationHandle.Create(Module + ".η"),
                H("Significand"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))), [F.Id("N")]), Sp, Eq, Sp, new
                    Formula.Fraction(F.Id("N"), new Formula.Power(D(1, 0), new Formula.Apply(F.Id("K"),
                    [F.Id("N")]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The notation eta denotes the real-valued Lean function η. The denominator uses a natural power."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-m"),
                DeclarationHandle.Create(Module + ".m"),
                H("Natural floor of the significand"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("m"), [F.Id("s")]), Sp, Eq, Sp, Seq(Lfloor, Sp, F.Id("s"), Rfloor,
                    Underscore, Grp(Seq(Mathbb, Grp(F.Id("N"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative s this is the ordinary floor."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-f"),
                DeclarationHandle.Create(Module + ".f"),
                H("Fractional part used in the coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("f"), [F.Id("s")]), Sp, Eq, Sp, Seq(F.Id("s"), Sp, Minus, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The natural floor is cast to the reals in the subtraction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-g"),
                DeclarationHandle.Create(Module + ".g"),
                H("Length from the current decade"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("g"), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, Seq(new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Lt, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])), D(1), D(0)]), Sp, Plus, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Eq, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])), new Formula.Apply(F.Id("f"), [F.Id("s")]), D(0)])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each conditional contributes zero when its digit comparison fails."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-a"),
                DeclarationHandle.Create(Module + ".A"),
                H("Complete-cell logarithmic coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("A"), [F.Id("d")]), Sp, Eq, Sp, Seq(Seq(Parenthesized(Seq(F.Id("d"),
                    Sp, Plus, Sp, D(1))), Sp, Cdot, Sp, new Formula.Apply(Log, [Seq(F.Id("d"), Sp, Plus, Sp,
                    D(1))])), Sp, Minus, Sp, Seq(F.Id("d"), Sp, Cdot, Sp, new Formula.Apply(Log, [F.Id("d")]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The digit and its successor are used as real numbers in the logarithms and products."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-b"),
                DeclarationHandle.Create(Module + ".B"),
                H("Partial-cell logarithmic coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("B"), [F.Id("s")]), Sp, Eq, Sp, Seq(Seq(F.Id("s"), Sp, Cdot, Sp, new
                    Formula.Apply(Log, [F.Id("s")])), Sp, Minus, Sp, Seq(new Formula.Apply(F.Id("m"), [F.Id("s")]),
                    Sp, Cdot, Sp, new Formula.Apply(Log, [new Formula.Apply(F.Id("m"), [F.Id("s")])]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The floor is cast to the reals in its product and logarithm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-cdigit"),
                DeclarationHandle.Create(Module + ".cDigit"),
                H("Complete-decade coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("cDigit"))), [F.Id("d")]), Sp, Eq, Sp, new
                    Formula.Fraction(Seq(new Formula.Fraction(D(1, 0), D(9)), Sp, Minus, Sp, new
                    Formula.Fraction(new Formula.Apply(F.Id("A"), [F.Id("d")]), new Formula.Apply(Log, [D(1, 0)]))),
                    D(9)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This coefficient depends only on the digit."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-d"),
                DeclarationHandle.Create(Module + ".D"),
                H("Zeroth-moment numerator"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("D"), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, Seq(new
                    Formula.Fraction(D(1), D(9)), Sp, Plus, Sp, new Formula.Apply(F.Id("g"), [F.Id("d"),
                    F.Id("s")])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant one ninth represents the complete earlier decades."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-e"),
                DeclarationHandle.Create(Module + ".E"),
                H("First-moment coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("E"), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, Seq(Seq(Seq(new
                    Formula.Fraction(D(1), D(9)), Sp, Plus, Sp, Seq(new Formula.Apply(Seq(Operatorname,
                    Grp(F.Id("cDigit"))), [F.Id("d")]), Sp, Cdot, Sp, new Formula.Apply(Log, [D(1, 0)]))), Sp, Plus,
                    Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Lt, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])), Seq(D(1), Sp, Minus, Sp, new Formula.Apply(F.Id("A"),
                    [F.Id("d")])), D(0)])), Sp, Plus, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))),
                    [Seq(F.Id("d"), Sp, Eq, Sp, new Formula.Apply(F.Id("m"), [F.Id("s")])), Seq(new
                    Formula.Apply(F.Id("f"), [F.Id("s")]), Sp, Minus, Sp, new Formula.Apply(F.Id("B"),
                    [F.Id("s")])), D(0)])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two piecewise terms distinguish a complete cell in the current decade from the partial cell."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-p"),
                DeclarationHandle.Create(Module + ".P"),
                H("Leading coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("P"), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, new
                    Formula.Fraction(Seq(Seq(D(1), Sp, Plus, Sp, Seq(D(9), Sp, Cdot, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Lt, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])), D(1), D(0)]))), Sp, Plus, Sp, Seq(D(9), Sp, Cdot, Sp,
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Eq, Sp, new
                    Formula.Apply(F.Id("m"), [F.Id("s")])), new Formula.Apply(F.Id("f"), [F.Id("s")]), D(0)]))),
                    Seq(D(9), Sp, Cdot, Sp, F.Id("s"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The denominator is nine times the real significand."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-phi"),
                DeclarationHandle.Create(Module + ".Φ"),
                H("Second coefficient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Phi, [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, Seq(new Formula.Fraction(new
                    Formula.Apply(F.Id("P"), [F.Id("d"), F.Id("s")]), new Formula.Apply(Log, [D(1, 0)])), Sp, Cdot,
                    Sp, Parenthesized(Seq(new Formula.Fraction(new Formula.Apply(F.Id("E"), [F.Id("d"), F.Id("s")]),
                    new Formula.Apply(F.Id("D"), [F.Id("d"), F.Id("s")])), Sp, Minus, Sp, Parenthesized(Seq(D(1),
                    Sp, Minus, Sp, new Formula.Apply(Log, [F.Id("s")])))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The numerator of the leading factor is P. Division by log(10) converts to the decade scale."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-clippedend"),
                DeclarationHandle.Create(Module + ".clippedEnd"),
                H("End of the current digit interval"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("clippedEnd"))), [F.Id("d"), F.Id("s")]), Sp,
                    Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("max"))), [F.Id("d"), new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("min"))), [Seq(F.Id("d"), Sp, Plus, Sp, D(1)),
                    F.Id("s")])]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoint is a real number bounded between the real values of d and d plus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-digitset-measurable"),
                DeclarationHandle.Create(Module + ".digitSet_measurable"),
                H("Measurability of the digit set"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("MeasurableSet"))), [new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("digitSet"))), [F.Id("d")])])))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The digit set is a countable union of measurable half-open intervals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-weight-measurable"),
                DeclarationHandle.Create(Module + ".weight_measurable"),
                H("Measurability of the digit weight"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("Measurable"))), [new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d")])])))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The measurable digit set carries the indicator of the constant function one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-weight-nonneg"),
                DeclarationHandle.Create(Module + ".weight_nonneg"),
                H("Nonnegativity of the digit weight"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("z"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(D(0), Sp, Leq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"),
                    F.Id("z")]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The indicator is zero or one at every real input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-weight-le-one"),
                DeclarationHandle.Create(Module + ".weight_le_one"),
                H("Upper bound on the digit weight"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("z"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"), F.Id("z")]), Sp, Leq,
                    Sp, D(1))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bound holds at every real input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-pow-k-bounds"),
                DeclarationHandle.Create(Module + ".pow_K_bounds"),
                H("Cutoff between successive powers of ten"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(D(1), Sp, Leq, Sp, F.Id("N")), Sp, Longrightarrow, Sp, Seq(Seq(new Formula.Power(D(1,
                    0), new Formula.Apply(F.Id("K"), [F.Id("N")])), Sp, Leq, Sp, F.Id("N")), Sp, Land, Sp,
                    Seq(F.Id("N"), Sp, Lt, Sp, new Formula.Power(D(1, 0), Seq(new Formula.Apply(F.Id("K"),
                    [F.Id("N")]), Sp, Plus, Sp, D(1))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower endpoint is included and the next power of ten is excluded."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-cell-subset-decade"),
                DeclarationHandle.Create(Module + ".cell_subset_decade"),
                H("Digit cells lie in their decades"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("Z")))), Comma, Sp),
                    Seq(Seq(Seq(D(1), Sp, Leq, Sp, F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Leq, Sp, D(9))), Sp,
                    Longrightarrow, Sp, Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("cell"))), [F.Id("d"),
                    F.Id("j")]), Sp, Subseteq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("Ico"))), [new
                    Formula.Power(D(1, 0), F.Id("j")), new Formula.Power(D(1, 0), Seq(F.Id("j"), Sp, Plus, Sp,
                    D(1)))])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For digits one through nine the cell stays inside the half-open decade, including digit nine at its upper boundary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-cell-disjoint"),
                DeclarationHandle.Create(Module + ".cell_disjoint"),
                H("Digit cells are disjoint across decades"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Seq(D(1), Sp, Leq, Sp, F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Leq, Sp, D(9))), Sp,
                    Longrightarrow, Sp, Seq(Seq(Seq(Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Seq(Mathbb,
                    Grp(F.Id("Z")))), Comma, Sp), Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb,
                    Grp(F.Id("Z")))), Comma, Sp), Seq(Seq(F.Id("i"), Sp, Neq, Sp, F.Id("j")), Sp, Longrightarrow,
                    Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("Disjoint"))), [new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("cell"))), [F.Id("d"), F.Id("i")]), new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("cell"))), [F.Id("d"), F.Id("j")])]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the pairwise disjointness of the family indexed by integer decades."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-digitset-scale-iff"),
                DeclarationHandle.Create(Module + ".digitSet_scale_iff"),
                H("Invariance under decimal scaling"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("Z")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(Seq(new Formula.Power(D(1, 0), F.Id("k")), Sp, Cdot, Sp, F.Id("x")), Sp, InMacro, Sp,
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("digitSet"))), [F.Id("d")])), Sp, Leftrightarrow,
                    Sp, Seq(F.Id("x"), Sp, InMacro, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("digitSet"))),
                    [F.Id("d")])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying by a positive integer power of ten, with negative exponents allowed, shifts the cell index by k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-printed-p-eq"),
                DeclarationHandle.Create(Module + ".printed_P_eq"),
                H("Leading coefficient as a quotient"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(F.Id("P"), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, new Formula.Fraction(new
                    Formula.Apply(F.Id("D"), [F.Id("d"), F.Id("s")]), F.Id("s")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity uses Lean real division, which is total at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-g-eq-clip"),
                DeclarationHandle.Create(Module + ".g_eq_clip"),
                H("Clipped length of the current digit interval"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(D(0), Sp, Leq, Sp, F.Id("s")), Sp, Longrightarrow, Sp, Seq(new Formula.Apply(F.Id("g"),
                    [F.Id("d"), F.Id("s")]), Sp, Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("min"))),
                    [D(1), new Formula.Apply(Seq(Operatorname, Grp(F.Id("max"))), [D(0), Seq(F.Id("s"), Sp, Minus,
                    Sp, F.Id("d"))])])))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison with the natural floor falls into the three cases below, at, and above the digit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-clippedend-eq"),
                DeclarationHandle.Create(Module + ".clippedEnd_eq"),
                H("End as start plus clipped length"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(D(0), Sp, Leq, Sp, F.Id("s")), Sp, Longrightarrow, Sp, Seq(new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("clippedEnd"))), [F.Id("d"), F.Id("s")]), Sp, Eq, Sp,
                    Seq(F.Id("d"), Sp, Plus, Sp, new Formula.Apply(F.Id("g"), [F.Id("d"), F.Id("s")]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The current cell starts at the real value of d. The length lies between zero and one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry-partial-log"),
                DeclarationHandle.Create(Module + ".partial_log"),
                H("Integral on the current digit interval"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(D(0), Sp, Leq, Sp, F.Id("s")), Sp, Longrightarrow, Sp, Seq(Seq(Int, Underscore,
                    Grp(F.Id("d")), Caret, Grp(new Formula.Apply(Seq(Operatorname, Grp(F.Id("clippedEnd"))),
                    [F.Id("d"), F.Id("s")])), Sp, new Formula.Apply(Log, [F.Id("z")]), Sp, F.Id("d"), F.Id("z")),
                    Sp, Eq, Sp, Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Lt,
                    Sp, new Formula.Apply(F.Id("m"), [F.Id("s")])), Seq(new Formula.Apply(F.Id("A"), [F.Id("d")]),
                    Sp, Minus, Sp, D(1)), D(0)]), Sp, Plus, Sp, new Formula.Apply(Seq(Operatorname,
                    Grp(F.Id("ite"))), [Seq(F.Id("d"), Sp, Eq, Sp, new Formula.Apply(F.Id("m"), [F.Id("s")])),
                    Seq(new Formula.Apply(F.Id("B"), [F.Id("s")]), Sp, Minus, Sp, new Formula.Apply(F.Id("f"),
                    [F.Id("s")])), D(0)]))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The completed cell contributes A(d) minus one, the partial cell contributes B(s) minus f(s), and an empty cell contributes zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry"),
                DeclarationHandle.Create(Module + ".η_bounds"),
                H("Decimal decade and significand"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).")),
                    Paragraph(Text("The leading-digit weight is the indicator of the union of the half-open intervals from d times 10 to the power j to (d+1) times the same power, for every integer j. Hyman's formulas use m equal to the floor of the significand and f equal to its fractional part. At an integral significand the current partial interval has length zero."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(Seq(D(1), Sp,
            Leq, Sp, F.Id("N")), Sp, Longrightarrow, Sp, Seq(D(1), Sp, Leq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))),
            [F.Id("N")]), Sp, Lt, Sp, D(1, 0))));
}
