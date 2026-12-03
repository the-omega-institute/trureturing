using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class CharacterSumsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The trace character and the second moment bound the sums needed to find disjoint translated arcs.",
        H("Characteristic-two character sums"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("charactersums-as-zero-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_zero_iff"),
                H("As zero iff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("asMap"), V("x")), Eq, D(0), Sp,
                    Leftrightarrow, Sp, Parenthesized(Seq(V("x"), Eq, D(0), Sp, Lor, Sp, V("x"), Eq, D(1)))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Factoring x²+x gives the two elements of the kernel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-kloosterman"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.kloosterman"),
                H("Kloosterman"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("A"), Comma, Sp, V("B"), InMacro, Sp, V("F"), Comma, Sp, App(Named("kloosterman"),
                    V("A"), V("B")), Eq, Sum, Underscore, Grp(V("u"), InMacro, Sp, V("F"), Comma, Sp, V("u"),
                    Neq, Sp, D(0)), App(Named("sign"), Seq(V("A"), Cdot, Sp, V("u"), Plus, V("B"), Slash,
                    V("u")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the trace sign with a linear and a reciprocal term over nonzero elements."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-neg-eq-self"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.neg_eq_self"),
                H("Neg eq self"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, Minus, V("x"), Eq, V("x")))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the characteristic-two negation identity in Mathlib, used here in a finite field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-as-range-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_range_iff"),
                H("As range iff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("u"), InMacro, Sp, V("F"), Comma, Sp, V("u"), InMacro, Sp, App(Named("range"),
                    Named("asMap")), Sp, Leftrightarrow, Sp, App(Named("tr"), V("u")), Eq, D(0)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The trace vanishes on the image, which has half the field cardinality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-two-pole-sum"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.two_pole_sum"),
                H("Two pole sum"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("k"), Comma, Sp, V("e"), InMacro, Sp, V("F"), Comma, Sp, App(Named("tr"), V("k")), Eq,
                    D(0), Sp, Rightarrow, Sp, Parenthesized(Seq(Exists, Sp, V("A"), InMacro, Sp, V("F"),
                    Comma, Sp, Sum, Underscore, Grp(V("x"), InMacro, Sp, V("F"), Comma, Sp, V("x"), Neq, Sp,
                    D(0), Comma, Sp, V("x"), Neq, Sp, D(1)), App(Named("sign"), Seq(V("k"), Cdot, Sp, V("x"),
                    Plus, V("e"), Slash, V("x"), Plus, V("e"), Slash, Parenthesized(Seq(V("x"), Plus,
                    D(1))))), Eq, App(Named("kloosterman"), V("A"), V("e")), Plus, App(Named("kloosterman"),
                    Seq(V("A"), Plus, D(1)), V("e"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a trace-zero linear coefficient, the substitution x ↦ x²+x replaces the two-pole sum by two Kloosterman sums."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-sum-as-fibers"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sum_as_fibers"),
                H("Sum as fibers"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("R"), InMacro, Sp, Named("AddCommMonoids"), Comma, Sp, Forall, Sp, V("g"), InMacro, Sp,
                    App(Named("Maps"), V("F"), V("R")), Comma, Sp, Sum, Underscore, Grp(V("x"), InMacro, Sp,
                    V("F")), App(V("g"), App(Named("asMap"), V("x"))), Eq, Sum, Underscore, Grp(V("u"),
                    InMacro, Sp, V("F"), Comma, Sp, App(Named("tr"), V("u")), Eq, D(0)),
                    Parenthesized(Seq(App(V("g"), V("u")), Plus, App(V("g"), V("u"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map has two preimages at every trace-zero value and none at trace-one values."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-pair-reciprocals"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.pair_reciprocals"),
                H("Pair reciprocals"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("e"), Comma, Sp, V("x"), InMacro, Sp, V("F"), Comma, Sp, Parenthesized(Seq(V("x"), Neq,
                    Sp, D(0), Sp, Land, Sp, V("x"), Neq, Sp, D(1))), Sp, Rightarrow, Sp, V("e"), Slash,
                    V("x"), Plus, V("e"), Slash, Parenthesized(Seq(V("x"), Plus, D(1))), Eq, V("e"), Slash,
                    App(Named("asMap"), V("x"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Away from the poles, the two reciprocal terms combine into a function of x²+x."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-tr"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr"),
                H("Tr"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("tr"), V("x")), Eq, App(Named("Trace"),
                    App(V("GF"), D(2)), V("F"), V("x")), InMacro, Sp, App(V("GF"), D(2))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the absolute trace to the binary prime field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-sign"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign"),
                H("Sign"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("sign"), V("x")), Eq,
                    Parenthesized(Seq(Named("if"), Sp, App(Named("tr"), V("x")), Eq, D(0), Named("then"), Sp,
                    D(1), Named("else"), Sp, Minus, D(1))), InMacro, Sp, Seq(Mathbb, Grp(V("Z")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The trace character takes value one at trace zero and minus one at trace one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-asmap"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.asMap"),
                H("As Map"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Named("asMap"),
                    InMacro, Sp, App(Named("AddHom"), V("F"), V("F")), Sp, Land, Sp, Parenthesized(Seq(Forall,
                    Sp, V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("asMap"), V("x")), Eq, V("x"),
                    Caret, Grp(D(2)), Plus, V("x")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use x ↦ x²+x as an additive map."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-tr-sq"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_sq"),
                H("Tr sq"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("tr"), Seq(V("x"), Caret, Grp(D(2)))),
                    Eq, App(Named("tr"), V("x"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Frobenius automorphism preserves the absolute trace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-tr-add"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_add"),
                H("Tr add"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), Comma, Sp, V("y"), InMacro, Sp, V("F"), Comma, Sp, App(Named("tr"), Seq(V("x"),
                    Plus, V("y"))), Eq, App(Named("tr"), V("x")), Plus, App(Named("tr"), V("y"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The absolute trace is additive."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-sign-sq"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_sq"),
                H("Sign sq"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("sign"), Seq(V("x"), Caret, Grp(D(2)))),
                    Eq, App(Named("sign"), V("x"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Squaring the trace argument preserves its sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-tr-surj"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_surj"),
                H("Tr surj"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("b"), InMacro, Sp, App(V("GF"), D(2)), Comma, Sp, Exists, Sp, V("x"), InMacro, Sp,
                    V("F"), Comma, Sp, App(Named("tr"), V("x")), Eq, V("b")))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite field extension is separable, so the absolute trace is onto."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-sign-add"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_add"),
                H("Sign add"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), Comma, Sp, V("y"), InMacro, Sp, V("F"), Comma, Sp, App(Named("sign"), Seq(V("x"),
                    Plus, V("y"))), Eq, App(Named("sign"), V("x")), Cdot, Sp, App(Named("sign"), V("y"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Addition of trace arguments multiplies the signs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-absolutetrace"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.absoluteTrace"),
                H("Absolute Trace"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp,
                    Named("absoluteTrace"), InMacro, Sp, App(Named("LinearMaps"), App(V("GF"), D(2)), V("F"),
                    App(V("GF"), D(2))), Sp, Land, Sp, Parenthesized(Seq(Forall, Sp, V("x"), InMacro, Sp,
                    V("F"), Comma, Sp, App(Named("absoluteTrace"), V("x")), Eq, App(Named("Trace"),
                    App(V("GF"), D(2)), V("F"), V("x"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the trace to express the characteristic-two additive character."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-tracesign-apply"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_apply"),
                H("Trace Sign apply"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("F"), Comma, Sp, App(Named("traceSign"), V("x")), Eq, Named("if"),
                    Sp, App(Named("absoluteTrace"), V("x")), Eq, D(0), Named("then"), Sp, D(1), Named("else"),
                    Sp, Minus, D(1)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Its value is given by the two possible binary traces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-tracesign-ne-one"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_ne_one"),
                H("Trace Sign ne one"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp,
                    Named("traceSign"), Neq, Sp, D(1), InMacro, Sp, App(Named("AddChar"), V("F"), Seq(Mathbb,
                    Grp(V("R"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unit character has real value one everywhere. Surjectivity of the trace gives an element with character value minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-k"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K"),
                H("K"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("c"), InMacro, Sp, V("F"), Comma, Sp, App(V("K"), V("c")), Eq, Sum, Underscore,
                    Grp(V("x"), InMacro, Sp, App(Named("Units"), V("F"))), App(Named("traceSign"),
                    Seq(App(Named("coe"), V("x"), V("F")), Plus, V("c"), Slash, App(Named("coe"), V("x"),
                    V("F")))), InMacro, Sp, Seq(Mathbb, Grp(V("R")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum is indexed by the units, with argument x+c/x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("charactersums-k-zero"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K_zero"),
                H("K zero"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, App(V("K"),
                    D(0)), Eq, Minus, D(1)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Character orthogonality gives total zero on the field. Omitting zero leaves minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-abs-k-le"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.abs_K_le"),
                H("Abs K le"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("c"), InMacro, Sp, V("F"), Comma, Sp, D(1, 6), Le, Sp, App(Named("fintypeCard"),
                    V("F")), Sp, Rightarrow, Sp, App(Named("abs"), App(V("K"), V("c"))), Le, Sp, Frac,
                    Grp(D(6)), Grp(D(5)), Cdot, Sp, App(Named("coe"), App(Named("fintypeCard"), V("F")),
                    Seq(Mathbb, Grp(V("R")))), Caret, Grp(Frac, Grp(D(3)), Grp(D(4)))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The size hypothesis is in the naturals. The bound takes the absolute value in the reals, casts the field cardinality to the reals, and uses real division and real exponentiation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("charactersums-tracesign"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign"),
                H("Trace Sign"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp,
                    Named("traceSign"), InMacro, Sp, App(Named("AddChar"), V("F"), Seq(Mathbb, Grp(V("R")))),
                    Sp, Land, Sp, Parenthesized(Seq(Forall, Sp, V("x"), InMacro, Sp, V("F"), Comma, Sp,
                    App(Named("traceSign"), V("x")), Eq, Parenthesized(Seq(Named("if"), Sp,
                    App(Named("absoluteTrace"), V("x")), Eq, D(0), Named("then"), Sp, D(1), Named("else"), Sp,
                    Minus, D(1)))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The binary trace determines a real-valued additive character."))),
                DescribeRole.Definition))));
    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
