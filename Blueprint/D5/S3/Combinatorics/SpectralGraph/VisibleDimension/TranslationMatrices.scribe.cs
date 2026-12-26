using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class TranslationMatricesDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.";

    private static readonly Formula
        b = F.Id("b"), C = F.Id("C"), e = F.Id("e"), I = F.Id("I"), i = F.Id("i"), k = F.Id("k"),
        M = F.Id("M"), T = F.Id("T"), t = F.Id("t"), V = F.Id("V"), v = F.Id("v"), w = F.Id("w"),
        x = F.Id("x"), y = F.Id("y"), z = F.Id("z");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The spectrum of a translation-invariant matrix on a finite abelian group is the set of values of a "
        + "Fourier transform, and for matrices K(x,y) = w(x+y) on a vector space over the field with two "
        + "elements it is the set of values of the Walsh transform.",
        H("Translation-Invariant Matrices and the Walsh Transform"),
        Blocks(
            Paragraph(Text("Let C be a finite abelian group and k a real function on C. The matrix with entries k(y - "
                + "x) does not change when x and y are shifted by the same group element. If k(-z) = k(z) for "
                + "all z, the matrix is symmetric. The group acts transitively on itself, so every vertex "
                + "sees as many dimensions as the matrix has distinct eigenvalues.")),
            Paragraph(Text("The eigenvectors do not depend on k. They are the characters of C, the homomorphisms psi "
                + "from C to the nonzero complex numbers, and the eigenvalue of psi is the sum of k(z) psi(z) "
                + "over all z. Counting visible dimensions becomes counting the values of this Fourier "
                + "transform.")),
            Paragraph(Text("An important case is a vector space V over the field F_2 with two elements, where x - y = "
                + "x + y and the characters are the signs (-1)^(xi(t)) for the linear forms xi. The Fourier "
                + "transform is then called the Walsh transform. For the weights 1 and 2 on the two unit "
                + "vectors of the plane over F_2, it has the values 3, 1, -1 and -3. They are different, so "
                + "every vertex sees all four dimensions. With the weights 1 and 1 the values are 2, 0, 0 and "
                + "-2, and one dimension stays hidden.")),
            Definition("translation-invariant-matrix", "translationMatrix",
                "Translation-invariant matrices",
                Rows(
                    Seq(Forall, Open, C, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", C),
                        CloseBracket, Open, k, Colon, C, To, Sp, Reals, Close, Open, x, Comma, y, Colon, C,
                        Close, Comma, SemiSpace, Sub(T, k), Open, x, Comma, y, Close, Eq, k, Open, y, Minus, x,
                        Close)),
                "The definition does not need C to be finite. Finiteness enters with the spectrum."),
            Definition("real-fourier-transform", "fourierR",
                "The real Fourier transform",
                Rows(
                    Seq(Forall, Open, C, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", C),
                        CloseBracket, OpenBracket, Fn("Fintype", C), CloseBracket, Open, k, Colon, C, To, Sp,
                        Reals, Close, Open, Psi, Colon, Fn("Hom", C, Seq(Complexes, Setminus, OpenBrace, D(0),
                        CloseBrace)), Close, Comma, SemiSpace, Seq(Widehat, Grp(k)), Open, Psi, Close, Eq, Re,
                        Open, Sub(Sum, Seq(z, Sp, InMacro, Sp, C)), k, Open, z, Close, Cdot, Sp, Psi, Open, z,
                        Close, Close)),
                "For an even function k the sum is real, because psi(-z) is the complex conjugate of "
                    + "psi(z). Taking the real part changes nothing in that case."),
            Theorem("spectrum-of-translation-matrices", "translationMatrix_spectrum",
                "The spectrum is the set of values of the Fourier transform",
                Rows(
                    Seq(Forall, Open, C, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", C),
                        CloseBracket, OpenBracket, Fn("Fintype", C), CloseBracket, OpenBracket,
                        Fn("DecidableEq", C), CloseBracket, Open, k, Colon, C, To, Sp, Reals, Close, Comma,
                        SemiSpace, Open, Forall, Sp, z, Sp, InMacro, Sp, C, Comma, SemiSpace, k, Open, Minus, z,
                        Close, Eq, k, Open, z, Close, Close, Rightarrow),
                    Indent(Open, Forall, Sp, Mu, Sp, InMacro, Sp, Reals, Comma, SemiSpace, Fn("mult", Sub(T, k),
                        Mu), Eq, Lvert, OpenBrace, Psi, Sp, InMacro, Sp, Fn("Hom", C, Seq(Complexes, Setminus,
                        OpenBrace, D(0), CloseBrace)), Sp, Mid, Sp, Seq(Widehat, Grp(k)), Open, Psi, Close, Eq,
                        Mu, CloseBrace, Rvert, Close),
                    Indent(Land, Open, Forall, Sp, x, Sp, InMacro, Sp, C, Comma, SemiSpace, Sub(v, x), Open,
                        Sub(T, k), Close, Eq, Lvert, OpenBrace, Seq(Widehat, Grp(k)), Open, Psi, Close, Mid, Sp,
                        Psi, Sp, InMacro, Sp, Fn("Hom", C, Seq(Complexes, Setminus, OpenBrace, D(0),
                        CloseBrace)), CloseBrace, Rvert, Close)), AssessedProvenance.FromRepo(),
                "Here mult(T_k,mu) is the dimension of the space of real vectors f with T_k f = mu f, "
                    + "and v_x is the visible dimension of the vertex x. The characters form an orthogonal "
                    + "basis of the complex functions on C and are eigenvectors of T_k. The real eigenspace "
                    + "for mu has the same dimension as the complex one, since the matrix is real.",
                "The function k has to be even. For the function on three rotations that is 1 at the "
                    + "generator and 0 elsewhere, the matrix is a cyclic shift. Its only real eigenvalue is "
                    + "1, but the real parts of the character sums also include -1/2. This example was "
                    + "checked by hand and is not compiled in Lean."),
            Definition("walsh-transform", "walsh",
                "The Walsh transform",
                Rows(
                    Seq(Forall, Open, V, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", V),
                        CloseBracket, OpenBracket, Fn("Module", Sub(Field, D(2)), V), CloseBracket, OpenBracket,
                        Fn("Fintype", V), CloseBracket, Open, w, Colon, V, To, Sp, Reals, Close, Open, Xi,
                        Colon, Fn("Hom", V, Sub(Field, D(2))), Close, Comma, SemiSpace, Seq(Widehat, Grp(w)),
                        Open, Xi, Close, Eq, Sub(Sum, Seq(t, Sp, InMacro, Sp, V)), w, Open, t, Close, Cdot,
                        Open, Minus, D(1), Close, Caret, Grp(Seq(Xi, Open, t, Close)))),
                "The forms xi are the linear maps from V to F_2, and the exponent is 0 or 1."),
            Definition("xor-matrix", "xorMatrix",
                "The matrix of a weight on differences",
                Rows(
                    Seq(Forall, Open, V, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", V),
                        CloseBracket, Open, w, Colon, V, To, Sp, Reals, Close, Open, x, Comma, y, Colon, V,
                        Close, Comma, SemiSpace, Sub(M, w), Open, x, Comma, y, Close, Eq, w, Open, x, Plus, y,
                        Close)),
                "Over F_2 the sum x + y is also the difference of x and y. For binary words it is the "
                    + "bitwise exclusive or. The diagonal entries are all w(0)."),
            Theorem("spectrum-of-xor-matrices", "xorMatrix_spectrum",
                "Spectrum and visibility for weights on binary words",
                Rows(
                    Seq(Forall, Open, V, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", V),
                        CloseBracket, OpenBracket, Fn("Module", Sub(Field, D(2)), V), CloseBracket, OpenBracket,
                        Fn("Fintype", V), CloseBracket, OpenBracket, Fn("DecidableEq", V), CloseBracket, Open,
                        w, Colon, V, To, Sp, Reals, Close, Comma),
                    Indent(Open, Forall, Sp, Mu, Sp, InMacro, Sp, Reals, Comma, SemiSpace, Fn("mult", Sub(M, w),
                        Mu), Eq, Lvert, OpenBrace, Xi, Sp, InMacro, Sp, Fn("Hom", V, Sub(Field, D(2))), Sp, Mid,
                        Sp, Seq(Widehat, Grp(w)), Open, Xi, Close, Eq, Mu, CloseBrace, Rvert, Close),
                    Indent(Land, Open, Forall, Sp, x, Sp, InMacro, Sp, V, Comma, SemiSpace, Sub(v, x), Open,
                        Sub(M, w), Close, Eq, Lvert, OpenBrace, Seq(Widehat, Grp(w)), Open, Xi, Close, Mid, Sp,
                        Xi, Sp, InMacro, Sp, Fn("Hom", V, Sub(Field, D(2))), CloseBrace, Rvert),
                    Indent(Indent(Land, Open, Sub(v, x), Open, Sub(M, w), Close, Eq, Lvert, Sp, V, Rvert, Sp,
                        Leftrightarrow, Sp, Seq(Widehat, Grp(w)), Say("is", "injective"), Close, Close))), AssessedProvenance.FromRepo(),
                "Every function on V is even, because -t = t. There are as many linear forms as "
                    + "vectors, so a vertex sees all dimensions exactly when different forms have different "
                    + "values."),
            Theorem("support-spans", "span_support_eq_top",
                "The support must span the space",
                Rows(
                    Seq(Forall, Open, V, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", V),
                        CloseBracket, OpenBracket, Fn("Module", Sub(Field, D(2)), V), CloseBracket, OpenBracket,
                        Fn("Fintype", V), CloseBracket, Open, w, Colon, V, To, Sp, Reals, Close, Comma,
                        SemiSpace, Open, Forall, Sp, Xi, Sp, InMacro, Sp, Fn("Hom", V, Sub(Field, D(2))), Comma,
                        SemiSpace, Xi, Sp, Neq, Sp, D(0), Rightarrow, Sp, Seq(Widehat, Grp(w)), Open, Xi, Close,
                        Neq, Sp, Seq(Widehat, Grp(w)), Open, D(0), Close, Close, Rightarrow),
                    Indent(Sub(Op("span"), Sub(Field, D(2))), OpenBrace, t, Sp, InMacro, Sp, V, Sp, Mid, Sp, t,
                        Neq, Sp, D(0), Land, Sp, w, Open, t, Close, Neq, Sp, D(0), CloseBrace, Eq, V)), AssessedProvenance.FromRepo(),
                "If the vectors t with w(t) nonzero lay in a proper subspace, some nonzero form xi "
                    + "would vanish on all of them, and its value would equal the value at the zero form. In "
                    + "particular an injective transform needs at least as many nonzero off-diagonal weights "
                    + "as the dimension of V.",
                "The converse is false. The weights 1 and 1 on the two unit vectors of the plane have a "
                    + "spanning support, and the transform takes the value 0 twice. This example was checked "
                    + "by hand and is not compiled in Lean."),
            Theorem("weights-on-a-basis", "walsh_injective_iff_of_support_basis",
                "Weights on a basis",
                Rows(
                    Seq(Forall, Open, V, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", V),
                        CloseBracket, OpenBracket, Fn("Module", Sub(Field, D(2)), V), CloseBracket, OpenBracket,
                        Fn("Fintype", V), CloseBracket, Open, I, Colon, Op("Type"), Close, OpenBracket,
                        Fn("Fintype", I), CloseBracket, Open, b, Colon, Fn("Basis", I, V), Close, Open, w,
                        Colon, V, To, Sp, Reals, Close, Comma),
                    Indent(Open, Forall, Sp, t, Sp, InMacro, Sp, V, Comma, SemiSpace, t, Neq, Sp, D(0), Land,
                        Open, Forall, Sp, i, Sp, InMacro, Sp, I, Comma, SemiSpace, t, Neq, Sp, Sub(b, i), Close,
                        Rightarrow, Sp, w, Open, t, Close, Eq, D(0), Close, Rightarrow),
                    Indent(Open, Seq(Widehat, Grp(w)), Say("is", "injective"), Sp, Leftrightarrow, Open, Forall,
                        Sp, e, Colon, I, To, OpenBrace, Minus, D(1), Comma, D(0), Comma, D(1), CloseBrace,
                        Comma, SemiSpace, Sub(Sum, Seq(i, Sp, InMacro, Sp, I)), Sub(e, i), Cdot, Sp, w, Open,
                        Sub(b, i), Close, Eq, D(0), Rightarrow, Sp, e, Eq, D(0), Close, Close)), AssessedProvenance.FromRepo(),
                "On a basis the transform is w(0) plus the sum of the weights w(b_i) with independent "
                    + "signs. Two such sums differ by twice a combination of the weights with coefficients "
                    + "-1, 0 and 1, so they agree for different signs exactly when such a combination "
                    + "vanishes.",
                "The weights 1, 2 and 4 satisfy no relation of this kind. The weights 1, 2 and 3 do, "
                    + "because 1 + 2 - 3 = 0.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Field => Seq(Mathbb, Grp(F.Id("F")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
