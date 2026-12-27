using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.PadicTree;

internal sealed class HurwitzSplittingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.";
    private static readonly LibraryNoteRef QuaternionAlgebras =
        LibraryNoteRef.Create("D5/L/Algebra/voight2021quaternion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At an odd prime the rational quaternions embed into the two by two matrices over the p-adic "
        + "numbers so that the Hurwitz quaternions become integral matrices, and divisibility by p can be "
        + "read from the entries.",
        H("Integral matrices for Hurwitz quaternions"),
        Blocks(
            Paragraph(
                Text("A rational quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(" with rational coefficients, where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its conjugate "),
                M(Overline, Grp(F.Id("x"))),
                Text(" has the opposite signs at "),
                M(F.Id("i")),
                Text(", "),
                M(F.Id("j")),
                Text(" and "),
                M(F.Id("k")),
                Text(", and its reduced norm "),
                M(
                    Op("N"), Open, F.Id("x"), Close, Eq, F.Id("x"), Overline, Grp(F.Id("x")), Eq, F.Id("a"), Caret,
                    Grp(D(2)), Plus, F.Id("b"), Caret, Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"),
                    Caret, Grp(D(2))),
                Text(" is multiplicative. The Hurwitz order "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(" is the ring of quaternions whose four coefficients are all integers or all halves of "
                    + "odd integers, and "),
                M(Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket),
                Text(" is the ring of quaternions that some power of "),
                M(F.Id("p")),
                Text(" carries into "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(".")),
            Paragraph(
                Text("Over the field "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" of "),
                M(F.Id("p")),
                Text("-adic numbers with "),
                M(F.Id("p")),
                Text(" odd, quaternions can be replaced by two by two matrices. The "),
                M(F.Id("p")),
                Text("-adic integers "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" are the numbers of absolute value at most one, and "),
                M(Op("v")),
                Text(" is the valuation.")),
            Definition("IsIntegralSplitting", "Integral splittings", IsIntegralSplittingFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A splitting is a ring homomorphism from the rational quaternions to the matrices. "
                        + "It is integral if every Hurwitz quaternion is mapped to a matrix with entries in "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text("."))),
            Theorem("trace_det", "Reduced trace and norm in matrix form", TraceDetFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("Every quaternion satisfies "),
                    M(
                        F.Id("x"), Caret, Grp(D(2)), Minus, D(2), Op("Re"), Open, F.Id("x"), Close, F.Id("x"), Plus,
                        Op("N"), Open, F.Id("x"), Close, Eq, D(0)),
                    Text(", and every two by two matrix satisfies the corresponding equation with its trace "
                        + "and determinant. The map "),
                    M(Varphi),
                    Text(" is injective, since the quaternions have no nontrivial ideals. If "),
                    M(F.Id("x")),
                    Text(" is not rational, then "),
                    M(Varphi, Open, F.Id("x"), Close),
                    Text(" is not a scalar matrix, and comparing the two equations gives the claim. For "
                        + "rational "),
                    M(F.Id("x")),
                    Text(" it is clear."))),
            Definition("content", "The content of a quaternion", ContentFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the exponent of the largest power of "),
                    M(F.Id("p")),
                    Text(" by which "),
                    M(F.Id("x")),
                    Text(" can be divided inside the Hurwitz order. It is negative when "),
                    M(F.Id("x")),
                    Text(" itself is not integral at "),
                    M(F.Id("p")),
                    Text(". If the set is empty or has no largest element, the value is zero by convention."))),
            Theorem("isLeast_content", "The content from the matrix", IsLeastContentFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An element of "),
                    M(Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket),
                    Text(" lies in "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(" exactly when its matrix is integral. One direction is the definition of an "
                        + "integral splitting. For the other, suppose that the matrix of "),
                    M(F.Id("y")),
                    Text(" is integral. Then so are the matrices of "),
                    M(F.Id("yi")),
                    Text(", "),
                    M(F.Id("yj")),
                    Text(" and "),
                    M(F.Id("yk")),
                    Text(", and their traces are twice the coefficients of "),
                    M(F.Id("y")),
                    Text(" up to sign. So these numbers have no "),
                    M(F.Id("p")),
                    Text(" in the denominator. Since "),
                    M(F.Id("p")),
                    Text(" is odd, the condition on the halves is not affected.")),
                Paragraph(
                    Text("That "),
                    M(F.Id("p")),
                    Text(" is odd need not be assumed. By the last theorem on this page there is no "
                        + "integral splitting at "),
                    M(F.Id("p"), Eq, D(2)),
                    Text(".")),
                Paragraph(
                    Text("The minimum does not depend on the integral splitting."))),
            Theorem("exists_integralSplitting", "Integral splittings exist exactly at odd primes", ExistsIntegralSplittingFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Matrices are written as lists of rows. For a solution of "),
                    M(Alpha, Caret, Grp(D(2)), Plus, Beta, Caret, Grp(D(2)), Eq, Minus, D(1)),
                    Text(" the two matrices satisfy the relations of "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(", so exactly one splitting has these values.")),
                Paragraph(
                    Text("If "),
                    M(F.Id("p")),
                    Text(" is odd, the squares modulo "),
                    M(F.Id("p")),
                    Text(" and the numbers "),
                    M(Minus, D(1), Minus, F.Id("b"), Caret, Grp(D(2))),
                    Text(" modulo "),
                    M(F.Id("p")),
                    Text(" together have more than "),
                    M(F.Id("p")),
                    Text(" members, so the equation has a solution modulo "),
                    M(F.Id("p")),
                    Text(", which lifts to "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(" by Newton approximation. For "),
                    M(F.Id("p"), Eq, D(2)),
                    Text(" there is no solution, because a sum of two squares is never "),
                    M(D(3)),
                    Text(" modulo "),
                    M(D(4)),
                    Text(".")),
                Paragraph(
                    Text("The last line says more: at "),
                    M(F.Id("p"), Eq, D(2)),
                    Text(" there is no integral splitting of any form. The images of "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(" would be two integral matrices of trace zero and determinant one whose product "
                        + "has trace zero. Already modulo four no two matrices are like this."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "hurwitz-splitting-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula IsIntegralSplittingFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma),
        Row(
            Quad, Sp, Op("Integral"), Open, Varphi, Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("x"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("i"),
            Comma, Sp, F.Id("j"), Sp, Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Comma,
            SemiSpace, Lvert, Sp, Varphi, Open, F.Id("x"), Close, Underscore, Grp(F.Id("ij")), Sp, Rvert, Sp, Leq, Sp,
            D(1)));

    private static Formula TraceDetFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Open, F.Id("x"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Op("tr"), Open, Varphi, Open, F.Id("x"), Close, Close, Eq, D(2), Op("Re"), Open, F.Id("x"),
            Close, Sp, Land, Sp, Op("det"), Open, Varphi, Open, F.Id("x"), Close, Close, Eq, Op("N"), Open, F.Id("x"),
            Close));

    private static Formula ContentFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Op("c"), Underscore,
            Grp(F.Id("p")), Open, F.Id("x"), Close, Eq, Op("sup"), OpenBrace, F.Id("c"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, Mid, Sp, F.Id("p"), Caret, Grp(Minus, F.Id("c")), F.Id("x"), Sp, InMacro, Sp, Mathcal,
            Grp(F.Id("H")), CloseBrace));

    private static Formula IsLeastContentFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma,
            SemiSpace, Op("Integral"), Open, Varphi, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("x"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket,
            Sp, Rightarrow, Sp, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("p"), Caret, Grp(Minus, F.Id("c")), F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")),
            Sp, Leftrightarrow, Sp, F.Id("c"), Sp, Leq, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("x"),
            Close, Close),
        Row(
            Quad, Sp, Land, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close, Eq, Op("min"), OpenBrace,
            Op("v"), Open, Varphi, Open, F.Id("x"), Close, Underscore, Grp(F.Id("ij")), Close, Sp, Mid, Sp, F.Id("i"),
            Comma, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, SemiSpace,
            Varphi, Open, F.Id("x"), Close, Underscore, Grp(F.Id("ij")), Sp, Neq, Sp, D(0), CloseBrace));

    private static Formula ExistsIntegralSplittingFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, Open, Open, Exists, Sp, Open,
            Alpha, Comma, Sp, Beta, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Comma,
            SemiSpace, Alpha, Caret, Grp(D(2)), Plus, Beta, Caret, Grp(D(2)), Eq, Minus, D(1), Close, Sp,
            Leftrightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Close),
        Row(
            Land, Sp, Open, Forall, Sp, Open, Alpha, Comma, Sp, Beta, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Underscore,
            Grp(F.Id("p")), Close, Comma, SemiSpace, Alpha, Caret, Grp(D(2)), Plus, Beta, Caret, Grp(D(2)), Eq, Minus,
            D(1), Sp, Rightarrow, Sp, Exists, Sp, Open, Varphi, Sp, Colon, Sp, Op("RingHom"), Open, Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore, Grp(D(2)), Open,
            Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma, SemiSpace, Op("Integral"),
            Open, Varphi, Close, Sp, Land, Sp, Forall, Sp, Open, SigmaLower, Sp, Colon, Sp, Op("RingHom"), Open,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore, Grp(D(2)),
            Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma),
        Row(
            Quad, Sp, Open, SigmaLower, Open, F.Id("i"), Close, Eq, OpenBracket, OpenBracket, D(0), Comma, Sp, D(1),
            CloseBracket, Comma, Sp, OpenBracket, Minus, D(1), Comma, Sp, D(0), CloseBracket, CloseBracket, Sp, Land,
            Sp, SigmaLower, Open, F.Id("j"), Close, Eq, OpenBracket, OpenBracket, Alpha, Comma, Sp, Beta,
            CloseBracket, Comma, Sp, OpenBracket, Beta, Comma, Sp, Minus, Alpha, CloseBracket, CloseBracket, Close,
            Sp, Leftrightarrow, Sp, SigmaLower, Eq, Varphi, Close),
        Row(
            Land, Sp, Open, Open, Exists, Sp, Open, Varphi, Sp, Colon, Sp, Op("RingHom"), Open, Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore, Grp(D(2)), Open,
            Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma, SemiSpace, Op("Integral"),
            Open, Varphi, Close, Close, Sp, Leftrightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Close));
}
