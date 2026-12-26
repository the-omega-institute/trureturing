using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class DoublingAlgebraDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Products and conjugates of the basis vectors in iterated Cayley–Dickson doublings over a field "
        + "with arbitrary parameters.",
        H("Cayley–Dickson algebras with arbitrary parameters"),
        Blocks(
            Paragraph(
                Text("The Cayley–Dickson process doubles an algebra with a conjugation. Started at the real "
                    + "numbers with all parameters equal to "),
                M(Minus, D(1)),
                Text(" it produces the complex numbers, the quaternions, the octonions and the sedenions, in "
                    + "dimensions "),
                M(D(2)),
                Text(", "),
                M(D(4)),
                Text(", "),
                M(D(8)),
                Text(" and "),
                M(D(1, 6)),
                Text(". The quaternions are not commutative, and the octonions are not associative. Here the "
                    + "process starts at an arbitrary field "),
                M(F.Id("F")),
                Text(", and every doubling has its own parameter.")),
            Paragraph(
                Text("Indices are natural numbers written in binary. The digit of "),
                M(F.Id("a")),
                Text(" at the position of value "),
                M(D(2), Caret, Grp(F.Id("t"))),
                Text(" is "),
                M(Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("a"), Close),
                Text(", and "),
                M(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" is the number whose digits are the sums modulo two of the digits of "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(".")),
            Definition("CD", "The underlying space", CDFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The parameters "),
                    M(F.Id("g")),
                    Text(" are part of the notation because the product depends on them."))),
            Definition("conj", "Conjugation", ConjFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Conjugation is a linear map that equals its own inverse."))),
            Definition("cdMul", "The product", CdMulFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("On "),
                    M(F.Id("A"), Open, F.Id("g"), Comma, Sp, D(0), Close, Sp, Eq, Sp, F.Id("F")),
                    Text(" the product is that of the field. The product is bilinear, has the unit "),
                    M(F.Id("e"), Underscore, Grp(D(0))),
                    Text(" and satisfies "),
                    M(
                        Open, F.Id("x"), Sp, F.Id("y"), Close, Caret, Grp(Star), Sp, Eq, Sp, F.Id("y"), Caret,
                        Grp(Star), Sp, F.Id("x"), Caret, Grp(Star)),
                    Text("."))),
            Definition("pair", "Elements of a doubling", PairFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the pair notation, with its type fixed to the doubled algebra."))),
            Theorem("pair_operations", "Product and conjugate of pairs", PairOperationsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These are the defining formulas of the doubling, stated for the multiplication and "
                        + "the conjugation of the algebra "),
                    M(F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Sp, Plus, Sp, D(1), Close),
                    Text("."))),
            Theorem("index_halves", "Indices and halves", IndexHalvesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An index below "),
                    M(D(2), Caret, Grp(F.Id("n"), Plus, D(1))),
                    Text(" belongs to the first or to the second copy of the smaller algebra. The other "
                        + "three equations say how the top digit behaves when digits are added modulo two."))),
            Definition("e", "The basis vectors", EFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("At level zero only the index zero is used. In the second formula the vectors on "
                        + "the right belong to "),
                    M(F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close),
                    Text(". The binary digits of an index "),
                    M(F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(" record in which copy the vector lies at each doubling."))),
            Definition("nrm", "Norm of a basis vector", NrmFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In the standard algebras every norm is "),
                    M(D(1)),
                    Text("."))),
            Definition("coeff", "Structure constants", CoeffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The sign "),
                    M(SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" is the recursive integer sign of the standard algebra. It is "),
                    M(D(1)),
                    Text(" for "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(". For "),
                    M(F.Id("n"), Sp, Plus, Sp, D(1)),
                    Text(" and "),
                    M(F.Id("p"), Comma, Sp, F.Id("q"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(" it satisfies "),
                    M(
                        SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("p"), Comma, Sp, F.Id("q"),
                        Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("p"), Comma, Sp,
                        F.Id("q"), Close),
                    Text(", "),
                    M(
                        SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("p"), Comma, Sp, D(2), Caret,
                        Grp(F.Id("n")), Sp, Plus, Sp, F.Id("q"), Close, Sp, Eq, Sp, SigmaLower, Underscore,
                        Grp(F.Id("n")), Open, F.Id("q"), Comma, Sp, F.Id("p"), Close),
                    Text(", "),
                    M(
                        SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, D(2), Caret, Grp(F.Id("n")), Sp,
                        Plus, Sp, F.Id("p"), Comma, Sp, F.Id("q"), Close, Sp, Eq, Sp, Varepsilon, Open, F.Id("q"),
                        Close, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("p"), Comma, Sp, F.Id("q"),
                        Close),
                    Text(" and "),
                    M(
                        SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, D(2), Caret, Grp(F.Id("n")), Sp,
                        Plus, Sp, F.Id("p"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("q"), Close,
                        Sp, Eq, Sp, Minus, Sp, Varepsilon, Open, F.Id("q"), Close, Sp, SigmaLower, Underscore,
                        Grp(F.Id("n")), Open, F.Id("q"), Comma, Sp, F.Id("p"), Close),
                    Text(", where "),
                    M(Varepsilon, Open, D(0), Close, Sp, Eq, Sp, D(1)),
                    Text(" and "),
                    M(Varepsilon, Open, F.Id("q"), Close, Sp, Eq, Sp, Minus, D(1)),
                    Text(" for "),
                    M(F.Id("q"), Sp, Neq, Sp, D(0)),
                    Text("."))),
            Definition("std", "The standard parameters", StdFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The algebra with these parameters is called the standard algebra."))),
            Definition("basis", "The ordered basis", BasisFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The vectors with indices below "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(" form a basis of "),
                    M(F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close),
                    Text(". Its order is that of the indices."))),
            Theorem("basis_products", "Products of basis vectors", BasisProductsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(OpenBracket, F.Id("x"), CloseBracket, Underscore, Grp(F.Id("r"))),
                    Text(" is the coordinate of "),
                    M(F.Id("x")),
                    Text(" at "),
                    M(F.Id("e"), Underscore, Grp(F.Id("r"))),
                    Text(". The product of two basis vectors is a multiple of one basis vector, and the "
                        + "third clause says that left multiplication by a basis vector permutes the "
                        + "coordinates and rescales them.")),
                Paragraph(
                    Text("The proof is an induction on "),
                    M(F.Id("n")),
                    Text(" with four cases, according to the halves in which "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(" lie. In each case the product formula leaves one product in "),
                    M(F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close),
                    Text(". If both indices lie in the upper half, the new factor is "),
                    M(F.Id("g"), Underscore, Grp(F.Id("n"))),
                    Text(" and the sign acquires a minus, which gives the factor "),
                    M(Minus, Sp, F.Id("g"), Underscore, Grp(F.Id("n"))),
                    Text("."))),
            Theorem("star_basis", "Conjugates and norms", StarBasisFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Conjugation fixes "),
                    M(F.Id("e"), Underscore, Grp(D(0)), Sp, Eq, Sp, D(1)),
                    Text(" and changes the sign of every other basis vector. The second clause identifies "
                        + "the number "),
                    M(F.Id("N"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Close),
                    Text(" as the norm of "),
                    M(F.Id("e"), Underscore, Grp(F.Id("a"))),
                    Text(". Both follow by induction on "),
                    M(F.Id("n")),
                    Text(" from the product and conjugation formulas."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-doubling-algebra-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula CDFormula() => Seq(
            Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("A"), Open,
            F.Id("g"), Comma, Sp, D(0), Close, Sp, Eq, Sp, F.Id("F"), Sp, Land, Sp, F.Id("A"), Open, F.Id("g"), Comma,
            Sp, F.Id("n"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"),
            Close, Sp, Times, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close);

    private static Formula ConjFormula() => Seq(
            Open, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, D(0), Close, Comma,
            Sp, Quad, Sp, F.Id("c"), Caret, Grp(Star), Sp, Eq, Sp, F.Id("c"), Close, Sp, Land, Sp, Open, Forall, Sp,
            F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("a"), Comma, Sp,
            F.Id("b"), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close, Comma, Sp, Quad, Sp,
            Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Caret, Grp(Star), Sp, Eq, Sp, Open, F.Id("a"), Caret,
            Grp(Star), Comma, Sp, Minus, F.Id("b"), Close, Close);

    private static Formula CdMulFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, InMacro, Sp, F.Id("A"),
            Open, F.Id("g"), Comma, Sp, F.Id("n"), Close, Comma, Sp, Quad, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"),
            Close, Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp, Eq, Sp, Open, F.Id("a"), Sp, F.Id("c"), Sp, Plus,
            Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp, F.Id("d"), Caret, Grp(Star), Sp, F.Id("b"), Comma, Sp,
            F.Id("d"), Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, F.Id("c"), Caret, Grp(Star), Close);

    private static Formula PairFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close,
            Comma, Sp, Quad, Sp, Op("pair"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, Open,
            F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"),
            Sp, Plus, Sp, D(1), Close);

    private static Formula PairOperationsFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp, F.Id("n"), Close,
            Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, InMacro, Sp, F.Id("A"), Open,
            F.Id("g"), Comma, Sp, F.Id("n"), Close, Comma, Sp, Quad, Sp, Op("pair"), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Op("pair"), Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp, Eq, Sp, Op("pair"),
            Open, F.Id("a"), Sp, F.Id("c"), Sp, Plus, Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp, F.Id("d"), Caret,
            Grp(Star), Sp, F.Id("b"), Comma, Sp, F.Id("d"), Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, F.Id("c"),
            Caret, Grp(Star), Close, Close, Sp, Land, Sp, Op("pair"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close,
            Caret, Grp(Star), Sp, Eq, Sp, Op("pair"), Open, F.Id("a"), Caret, Grp(Star), Comma, Sp, Minus, F.Id("b"),
            Close);

    private static Formula IndexHalvesFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open, Forall, Sp,
            F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"), Plus, D(1)), Comma, Sp, Quad, Sp, F.Id("a"), Sp, Lt,
            Sp, D(2), Caret, Grp(F.Id("n")), Sp, Lor, Sp, Exists, Sp, F.Id("i"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("a"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp,
            F.Id("i"), Close, Sp, Land, Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, Op("xor"), Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")),
            Sp, Plus, Sp, F.Id("j"), Close, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, Op("xor"), Open,
            F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Land, Sp, Op("xor"), Open, D(2), Caret, Grp(F.Id("n")), Sp,
            Plus, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp,
            Op("xor"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Land, Sp, Op("xor"), Open, D(2), Caret,
            Grp(F.Id("n")), Sp, Plus, Sp, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"),
            Close, Sp, Eq, Sp, Op("xor"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close);

    private static Formula EFormula() => Seq(
            Open, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("e"),
            Underscore, Grp(F.Id("p")), Sp, Eq, Sp, D(1), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"), Comma, Sp,
            D(0), Close, Close, Sp, Land, Sp, Forall, Sp, F.Id("n"), Comma, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("e"), Underscore, Grp(F.Id("p")), Sp, Eq, Sp, Begin,
            Grp(F.Id("cases")), Sp, Open, F.Id("e"), Underscore, Grp(F.Id("p")), Comma, Sp, D(0), Close, Sp, Amp, Sp,
            F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, RowBreak, Sp, Open, D(0), Comma, Sp, F.Id("e"),
            Underscore, Grp(F.Id("p"), Sp, Minus, Sp, D(2), Caret, Grp(F.Id("n"))), Close, Sp, Amp, Sp, D(2), Caret,
            Grp(F.Id("n")), Sp, Leq, Sp, F.Id("p"), Sp, End, Grp(F.Id("cases")), Sp, InMacro, Sp, F.Id("A"), Open,
            F.Id("g"), Comma, Sp, F.Id("n"), Sp, Plus, Sp, D(1), Close);

    private static Formula NrmFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            F.Id("N"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Close, Sp, Eq, Sp, Prod, Underscore,
            Grp(F.Id("t"), Sp, Lt, Sp, F.Id("n"), Comma, Sp, Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("a"),
            Close, Sp, Eq, Sp, D(1)), Sp, Open, Minus, Sp, F.Id("g"), Underscore, Grp(F.Id("t")), Close);

    private static Formula CoeffFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("c"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Prod, Underscore, Grp(F.Id("t"), Sp, Lt, Sp, F.Id("n"), Comma, Sp, Op("bit"),
            Underscore, Grp(F.Id("t")), Open, F.Id("a"), Close, Sp, Eq, Sp, Op("bit"), Underscore, Grp(F.Id("t")),
            Open, F.Id("b"), Close, Sp, Eq, Sp, D(1)), Sp, Open, Minus, Sp, F.Id("g"), Underscore, Grp(F.Id("t")),
            Close);

    private static Formula StdFormula() => Seq(
            Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Op("std"),
            Underscore, Grp(F.Id("t")), Sp, Eq, Sp, Minus, D(1));

    private static Formula BasisFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Op("basis"), Open,
            F.Id("g"), Comma, Sp, F.Id("n"), Close, Sp, Eq, Sp, Open, F.Id("e"), Underscore, Grp(F.Id("k")), Close,
            Underscore, Grp(D(0), Sp, Leq, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))));

    private static Formula BasisProductsFormula() => Seq(
            Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open, Forall, Sp,
            F.Id("k"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Op("basis"), Open, F.Id("g"),
            Comma, Sp, F.Id("n"), Close, Underscore, Grp(F.Id("k")), Sp, Eq, Sp, F.Id("e"), Underscore,
            Grp(F.Id("k")), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"),
            Underscore, Grp(F.Id("b")), Sp, Eq, Sp, F.Id("c"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, F.Id("e"), Underscore, Grp(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
            Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("a"), Comma, Sp, F.Id("r"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("A"), Open, F.Id("g"),
            Comma, Sp, F.Id("n"), Close, Comma, Sp, Quad, Sp, OpenBracket, F.Id("e"), Underscore, Grp(F.Id("a")), Sp,
            F.Id("x"), CloseBracket, Underscore, Grp(F.Id("r")), Sp, Eq, Sp, F.Id("c"), Underscore, Grp(F.Id("n")),
            Open, F.Id("a"), Comma, Sp, Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("r"), Close, Close, Sp,
            OpenBracket, F.Id("x"), CloseBracket, Underscore, Grp(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("r"),
            Close), Close);

    private static Formula StarBasisFormula() => Seq(
            Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("e"), Underscore,
            Grp(F.Id("a")), Caret, Grp(Star), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, F.Id("e"), Underscore,
            Grp(F.Id("a")), Sp, Amp, Sp, F.Id("a"), Sp, Eq, Sp, D(0), Sp, RowBreak, Sp, Minus, Sp, F.Id("e"),
            Underscore, Grp(F.Id("a")), Sp, Amp, Sp, F.Id("a"), Sp, Neq, Sp, D(0), Sp, End, Grp(F.Id("cases")), Sp,
            Quad, Sp, Land, Sp, Quad, Sp, F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"), Underscore,
            Grp(F.Id("a")), Caret, Grp(Star), Sp, Eq, Sp, F.Id("N"), Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Close, Sp, Cdot, Sp, D(1));
}
