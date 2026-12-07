using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class BinaryCertificatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial masks encode arithmetic over binary extensions and certify translation data for the finite range.",
        H("Binary finite-field certificates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-one"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_one"),
                H("Decode one"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CommRings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))),
                    Comma, Sp, D(0), Lt, V("n"), Sp, Rightarrow, Sp, App(Named("decode"), V("x"), V("n"),
                    D(1)), Eq, D(1)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A mask supported at the constant coefficient evaluates to one as soon as that coefficient is included."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-xor"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_xor"),
                H("Decode xor"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CharTwoCommRings"), Comma, Sp, Forall, Sp,
                    V("x"), InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), Comma, Sp, V("a"), Comma, Sp,
                    V("b"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("decode"), V("x"),
                    V("n"), App(Named("xor"), V("a"), V("b"))), Eq, App(Named("decode"), V("x"), V("n"),
                    V("a")), Plus, App(Named("decode"), V("x"), V("n"), V("b"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exclusive-or of coefficients is addition in characteristic two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-reducestep"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.reduceStep"),
                H("Reduce Step"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("q"), Comma, Sp, V("f"), Comma, Sp, V("v"), InMacro, Sp, Seq(Mathbb,
                    Grp(V("N"))), Comma, Sp, App(Named("reduceStep"), V("q"), V("f"), V("v")), Eq,
                    Named("if"), Sp, V("q"), Le, Sp, D(2), Cdot, Sp, V("v"), Named("then"), Sp,
                    App(Named("xor"), Seq(D(2), Cdot, Sp, V("v")), V("f")), Named("else"), Sp, D(2), Cdot, Sp,
                    V("v")))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply a bit mask by the indeterminate and reduce by the modulus if the leading bit reaches its degree."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-zero"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_zero"),
                H("Decode zero"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CommRings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))),
                    Comma, Sp, App(Named("decode"), V("x"), V("n"), D(0)), Eq, D(0)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All coefficients vanish in the zero mask."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-shift"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_shift"),
                H("Decode shift"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CommRings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), Comma, Sp, V("a"), Comma, Sp, V("k"),
                    InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("decode"), V("x"), Seq(V("n"),
                    Plus, V("k")), App(Named("shift"), V("a"), V("k"))), Eq, V("x"), Caret, Grp(V("k")), Cdot,
                    Sp, App(Named("decode"), V("x"), V("n"), V("a"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Shifting the coefficient mask inserts a power of the indeterminate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-mem-fourspan"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.mem_fourSpan"),
                H("Mem four Span"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("a"), Comma, Sp, V("b"), Comma, Sp, V("x"), InMacro, Sp, V("F"), Comma, Sp, V("x"),
                    InMacro, Sp, App(Named("fourSpan"), V("a"), V("b")), Sp, Leftrightarrow, Sp, V("x"),
                    InMacro, Sp, OpenBrace, D(0), Comma, Sp, V("a"), Comma, Sp, V("b"), Comma, Sp, V("a"),
                    Plus, V("b"), CloseBrace))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Membership is given by the four listed linear combinations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-card-fourspan"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.card_fourSpan"),
                H("Card four Span"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("a"), Comma, Sp, V("b"), InMacro, Sp, V("F"), Comma, Sp, Parenthesized(Seq(V("a"), Neq,
                    Sp, D(0), Sp, Land, Sp, V("b"), Neq, Sp, D(0), Sp, Land, Sp, V("a"), Neq, Sp, V("b"))),
                    Sp, Rightarrow, Sp, App(Named("natCard"), App(Named("fourSpan"), V("a"), V("b"))), Eq,
                    D(4)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonzero distinct generators give four different combinations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-append"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_append"),
                H("Decode append"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CommRings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), Comma, Sp, V("a"), InMacro, Sp,
                    Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("decode"), V("x"), Seq(V("n"), Plus, D(1)),
                    V("a")), Eq, Parenthesized(Seq(Named("if"), Sp, App(Named("testBit"), V("a"), D(0)),
                    Named("then"), Sp, D(1), Named("else"), Sp, D(0))), Plus, V("x"), Cdot, Sp,
                    App(Named("decode"), V("x"), V("n"), App(Named("floor"), Seq(V("a"), Slash, D(2))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bit test supplies a coefficient in R. The quotient of the mask by two uses natural-number division, with the result rounded down."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode-extend"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_extend"),
                H("Decode extend"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("CommRings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("m"), Comma, Sp, V("n"), Comma, Sp, V("a"),
                    InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp, Parenthesized(Seq(V("a"), Lt, D(2),
                    Caret, Grp(V("m")), Sp, Land, Sp, V("m"), Le, Sp, V("n"))), Sp, Rightarrow, Sp,
                    App(Named("decode"), V("x"), V("n"), V("a")), Eq, App(Named("decode"), V("x"), V("m"),
                    V("a"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Additional coefficient positions above the mask bound contribute zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-binarypolynomial"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.binaryPolynomial"),
                H("Binary Polynomial"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("m"), Comma, Sp, V("f"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma,
                    Sp, App(Named("binaryPolynomial"), V("m"), V("f")), Eq, App(Named("decode"), V("X"),
                    Seq(V("m"), Plus, D(1)), V("f")), InMacro, Sp, App(V("GF"), D(2)), OpenBracket, V("X"),
                    CloseBracket))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Interpret the modulus mask in the polynomial ring over the binary prime field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-irreducible-of-moduluscheck"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.irreducible_of_modulusCheck"),
                H("Irreducible of modulus Check"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("m"), Comma, Sp, V("f"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma,
                    Sp, Parenthesized(Seq(D(2), Le, Sp, V("m"), Sp, Land, Sp, App(Named("logTwo"), V("f")),
                    Eq, V("m"), Sp, Land, Sp, App(Named("frobeniusX"), V("m"), V("f"), V("m")), Eq, D(2), Sp,
                    Land, Sp, Parenthesized(Seq(Forall, Sp, V("p"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))),
                    Comma, Sp, Parenthesized(Seq(App(Named("Prime"), V("p")), Sp, Land, Sp, V("p"), Mid, Sp,
                    V("m"))), Sp, Rightarrow, Sp, App(Named("polynomialGcd"), V("m"), Seq(V("m"), Plus, D(2)),
                    V("f"), App(Named("xor"), App(Named("frobeniusX"), V("m"), V("f"), App(Named("floor"),
                    Seq(V("m"), Slash, V("p")))), D(2))), Eq, D(1))))), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(App(Named("Irreducible"), App(Named("binaryPolynomial"), V("m"),
                    V("f"))), Sp, Land, Sp, App(Named("natDegree"), App(Named("binaryPolynomial"), V("m"),
                    V("f"))), Eq, V("m")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The premise expands the private Boolean test under m ≥ 2. Here logTwo is the natural floor of the base-two logarithm. frobeniusX starts at mask 2 and iterates modular squaring using multiply with q = 2^m and fuel m. polynomialGcd(m,n,a,b) starts with fuel n, returns zero at fuel zero, returns a when b is zero at positive fuel, and otherwise recurses on b and the remainder of a by b. Each remainder step XORs a shifted divisor when its candidate leading bit is set, testing shifts from m − logTwo(b) down to zero with natural truncated subtraction in the fuel m + 1 − logTwo(b). The prime-divisor tests use the natural quotient m/p."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-finitetranslationcertificate"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.finiteTranslationCertificate"),
                H("Finite Translation Certificate"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("m"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp,
                    Parenthesized(Seq(D(5), Le, Sp, V("m"), Sp, Land, Sp, V("m"), Le, Sp, D(1, 5))), Sp,
                    Rightarrow, Sp, Parenthesized(Seq(Exists, Sp, V("H"), Comma, Sp, V("K"), InMacro, Sp,
                    App(Named("AddSubgroups"), App(V("GF"), Seq(D(2), Caret, Grp(V("m"))))), Comma, Sp,
                    App(Named("natCard"), V("H")), Eq, D(4), Sp, Land, Sp, App(Named("natCard"), V("K")), Eq,
                    D(4), Sp, Land, Sp, Parenthesized(Seq(Exists, Sp, DeltaLower, InMacro, Sp, App(V("GF"),
                    Seq(D(2), Caret, Grp(V("m")))), Comma, Sp, App(Named("Trace"), App(V("GF"), D(2)),
                    App(V("GF"), Seq(D(2), Caret, Grp(V("m")))), DeltaLower), Eq, D(1), Sp, Land, Sp,
                    Parenthesized(Seq(Forall, Sp, V("h"), InMacro, Sp, V("H"), Comma, Sp, Forall, Sp, V("k"),
                    InMacro, Sp, V("K"), Comma, Sp, V("h"), Plus, V("k"), Neq, Sp, D(1), Sp, Land, Sp,
                    App(Named("Trace"), App(V("GF"), D(2)), App(V("GF"), Seq(D(2), Caret, Grp(V("m")))),
                    Seq(V("h"), Slash, Parenthesized(Seq(D(1), Plus, V("h"), Plus, V("k"))), Caret,
                    Grp(D(2)))), Eq, D(0)))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("H and K are additive subgroups of the specified finite field. natCard counts their underlying types. Trace is the field trace to GF(2), and the obstruction vanishes for each pair of elements."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binarycertificates-trace"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.trace"),
                H("Trace"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("q"), Comma, Sp, V("f"), Comma, Sp, V("m"), Comma, Sp, V("n"), Comma,
                    Sp, V("a"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("trace"), V("q"),
                    V("f"), V("m"), D(0), V("a")), Eq, D(0), Sp, Land, Sp, App(Named("trace"), V("q"), V("f"),
                    V("m"), Seq(V("n"), Plus, D(1)), V("a")), Eq, App(Named("xor"), V("a"),
                    App(Named("trace"), V("q"), V("f"), V("m"), V("n"), App(Named("multiply"), V("q"), V("f"),
                    V("m"), V("a"), V("a"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The parameters q, f, m, n and a are natural numbers. The squaring step uses m as the multiplication fuel and the outer recurrence runs for n steps."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-decode"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode"),
                H("Decode"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("R"), InMacro, Sp, Named("Semirings"), Comma, Sp, Forall, Sp, V("x"),
                    InMacro, Sp, V("R"), Comma, Sp, Forall, Sp, V("n"), Comma, Sp, V("a"), InMacro, Sp,
                    Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("decode"), V("x"), V("n"), V("a")), Eq,
                    Sum, Underscore, Grp(V("i"), Lt, V("n")), Parenthesized(Seq(Named("if"), Sp,
                    App(Named("testBit"), V("a"), V("i")), Named("then"), Sp, D(1), Named("else"), Sp, D(0))),
                    Cdot, Sp, V("x"), Caret, Grp(V("i"))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bit test supplies a coefficient of zero or one in the semiring R. The sum runs over the natural indices below n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-fourspan"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.fourSpan"),
                H("Four Span"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("a"), Comma, Sp, V("b"), InMacro, Sp, V("F"), Comma, Sp, App(Named("fourSpan"), V("a"),
                    V("b")), InMacro, Sp, App(Named("AddSubgroups"), V("F")), Sp, Land, Sp,
                    Parenthesized(Seq(Forall, Sp, V("x"), InMacro, Sp, V("F"), Comma, Sp, V("x"), InMacro, Sp,
                    App(Named("fourSpan"), V("a"), V("b")), Sp, Leftrightarrow, Sp, V("x"), InMacro, Sp,
                    OpenBrace, D(0), Comma, Sp, V("a"), Comma, Sp, V("b"), Comma, Sp, V("a"), Plus, V("b"),
                    CloseBrace))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is an additive subgroup of a characteristic-two field, with the displayed four candidates as its underlying set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-multiply"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.multiply"),
                H("Multiply"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("q"), Comma, Sp, V("f"), Comma, Sp, V("n"), Comma, Sp, V("a"), Comma,
                    Sp, V("b"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma, Sp, App(Named("multiply"),
                    V("q"), V("f"), D(0), V("a"), V("b")), Eq, D(0), Sp, Land, Sp, Parenthesized(Seq(V("b"),
                    Eq, D(0), Sp, Rightarrow, Sp, App(Named("multiply"), V("q"), V("f"), Seq(V("n"), Plus,
                    D(1)), V("a"), V("b")), Eq, D(0))), Sp, Land, Sp, Parenthesized(Seq(V("b"), Neq, Sp, D(0),
                    Sp, Rightarrow, Sp, App(Named("multiply"), V("q"), V("f"), Seq(V("n"), Plus, D(1)),
                    V("a"), V("b")), Eq, Parenthesized(Seq(Named("if"), Sp, App(Named("testBit"), V("b"),
                    D(0)), Named("then"), Sp, App(Named("xor"), V("a"), App(Named("multiply"), V("q"), V("f"),
                    V("n"), App(Named("reduceStep"), V("q"), V("f"), V("a")), App(Named("floor"), Seq(V("b"),
                    Slash, D(2))))), Named("else"), Sp, App(Named("multiply"), V("q"), V("f"), V("n"),
                    App(Named("reduceStep"), V("q"), V("f"), V("a")), App(Named("floor"), Seq(V("b"), Slash,
                    D(2))))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The multiplication recurrence uses natural-number division rounded down in each shift of b."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binarycertificates-subgroup"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.subgroup"),
                H("Subgroup"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("a"), Comma, Sp, V("b"), InMacro, Sp, Seq(Mathbb, Grp(V("N"))), Comma,
                    Sp, App(Named("subgroup"), V("a"), V("b")), Eq, OpenBracket, D(0), Comma, Sp, V("a"),
                    Comma, Sp, V("b"), Comma, Sp, App(Named("xor"), V("a"), V("b")), CloseBracket))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("List the binary linear span of the two masks."))),
                DescribeRole.Definition))));
    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
