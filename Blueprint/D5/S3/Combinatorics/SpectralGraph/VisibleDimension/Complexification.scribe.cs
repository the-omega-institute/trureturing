using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class ComplexificationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.";

    private static readonly Formula
        b = F.Id("b"), f = F.Id("f"), G = F.Id("G"), g = F.Id("g"), i = F.Id("i"), j = F.Id("j"),
        n = F.Id("n"), T = F.Id("T"), U = F.Id("U"), W = F.Id("W"), Y = F.Id("Y"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An irreducible real summand of a permutation representation stays irreducible over the complex "
        + "numbers, or it splits into an irreducible representation and its complex conjugate.",
        H("Complexification of Irreducible Real Summands"),
        Blocks(
            Paragraph(Text("Let a group G act on a set Y. It acts on real and on complex functions on Y by moving the "
                + "points. A linear subspace that G maps to itself is a subrepresentation, and it is "
                + "irreducible if it is nonzero and contains no other subrepresentation except zero. The sets "
                + "of subrepresentations are written Sub_G(R^Y) and Sub_G(C^Y).")),
            Paragraph(Text("A space that is irreducible over the real numbers can split when complex numbers are "
                + "allowed. The rotations of a triangle act irreducibly on the real plane of vectors (a, b, "
                + "c) with a + b + c = 0. Over the complex numbers this plane is the sum of the lines through "
                + "(1, w, w^2) and (1, w^2, w), where w is a primitive cube root of unity. These two lines "
                + "are complex conjugates of each other.")),
            Paragraph(Text("Frobenius and Schur sorted irreducible complex representations into three types. The type "
                + "depends on whether some basis makes all matrices real, and on whether the character, which "
                + "is the trace of the matrices, is real. A representation of G on a complex vector space W "
                + "is a homomorphism rho from G to the group of invertible linear maps of W, and Rep(G,W) is "
                + "the set of these homomorphisms.")),
            Definition("real-type", "IsRealType",
                "Representations of real type",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, W, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", W), CloseBracket,
                        OpenBracket, Fn("Module", Complexes, W), CloseBracket, Open, Rho, Colon, Fn("Rep", G,
                        W), Close, Comma, SemiSpace, Fn("IsRealType", Rho), Sp, Leftrightarrow),
                    Indent(Exists, Sp, n, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp, b, Sp,
                        InMacro, Sp, Fn("Basis", Fn("Fin", n), W), Comma, SemiSpace, Forall, Sp, g, Sp, InMacro,
                        Sp, G, Comma, SemiSpace, Forall, Sp, i, Comma, j, Sp, InMacro, Sp, Fn("Fin", n), Comma,
                        SemiSpace, Sub(Op("coeff"), Seq(b, Comma, i)), Open, Rho, Open, g, Close, Sub(b, j),
                        Close, InMacro, Sp, Reals)),
                "Basis(Fin(n),W) is the set of bases of W with n members, and coeff with indices b and "
                    + "i is the coefficient of the basis vector b_i. A representation of real type is "
                    + "finite-dimensional."),
            Definition("complex-type", "IsComplexType",
                "Representations of complex type",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, W, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", W), CloseBracket,
                        OpenBracket, Fn("Module", Complexes, W), CloseBracket, Open, Rho, Colon, Fn("Rep", G,
                        W), Close, Comma, SemiSpace, Fn("IsComplexType", Rho), Sp, Leftrightarrow, Sp, Exists,
                        Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, Neg, Open, Fn("tr", Seq(Rho, Open, g,
                        Close)), Sp, InMacro, Sp, Reals, Close)),
                "The function that sends g to the trace of rho(g) is the character of rho."),
            Definition("quaternionic-type", "IsQuaternionicType",
                "Representations of quaternionic type",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, W, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", W), CloseBracket,
                        OpenBracket, Fn("Module", Complexes, W), CloseBracket, Open, Rho, Colon, Fn("Rep", G,
                        W), Close, Comma, SemiSpace, Fn("IsQuaternionicType", Rho), Sp, Leftrightarrow, Open,
                        Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, Fn("tr", Seq(Rho, Open, g, Close)),
                        Sp, InMacro, Sp, Reals, Close, Land, Sp, Neg, Sp, Fn("IsRealType", Rho))),
                "The smallest example is the two-dimensional representation of the quaternion group "
                    + "with eight elements. Its character has the values 2, -2 and 0, but no basis makes all "
                    + "its matrices real. This example was checked by hand and is not compiled in Lean."),
            Definition("complex-permutation-representation", "permRepC",
                "The complex permutation representation",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        Open, g, Colon, G, Close, Open, f, Colon, Sup(Complexes, Y), Close, Open, y, Colon, Y,
                        Close, Comma, SemiSpace, Open, Pi, Open, g, Close, f, Close, Open, y, Close, Eq, f,
                        Open, Sup(g, Seq(Minus, D(1))), Cdot, Sp, y, Close)),
                "The formula is the same as for real functions."),
            Definition("real-part", "reMap",
                "Real part of a function",
                Rows(
                    Seq(Forall, Open, Y, Colon, Op("Type"), Close, Open, f, Colon, Sup(Complexes, Y), Close,
                        Open, y, Colon, Y, Close, Comma, SemiSpace, Open, Re, Sp, f, Close, Open, y, Close, Eq,
                        Re, Open, f, Open, y, Close, Close)),
                "The map from C^Y to R^Y is linear over the real numbers and commutes with the action "
                    + "of G."),
            Definition("imaginary-part", "imMap",
                "Imaginary part of a function",
                Rows(
                    Seq(Forall, Open, Y, Colon, Op("Type"), Close, Open, f, Colon, Sup(Complexes, Y), Close,
                        Open, y, Colon, Y, Close, Comma, SemiSpace, Open, Op("Im"), f, Close, Open, y, Close,
                        Eq, Fn("Im", Seq(f, Open, y, Close)))),
                "This map is also linear over the real numbers and commutes with the action of G."),
            Definition("real-functions-as-complex-functions", "ofR",
                "Real functions as complex functions",
                Rows(
                    Seq(Forall, Open, Y, Colon, Op("Type"), Close, Open, f, Colon, Sup(Reals, Y), Close, Open,
                        y, Colon, Y, Close, Comma, SemiSpace, Open, Iota, Sp, f, Close, Open, y, Close, Eq, f,
                        Open, y, Close, InMacro, Sp, Complexes)),
                "The map iota embeds R^Y in C^Y."),
            Definition("conjugate-representation", "conjRep",
                "The conjugate subrepresentation",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        Open, T, Colon, Sub(Op("Sub"), G), Open, Sup(Complexes, Y), Close, Close, Comma,
                        SemiSpace, Seq(Overline, Grp(T)), Eq, OpenBrace, f, Sp, InMacro, Sp, Sup(Complexes, Y),
                        Sp, Mid, Sp, Seq(Overline, Grp(f)), Sp, InMacro, Sp, T, CloseBrace)),
                "The bar over a function denotes complex conjugation of its values. G only moves "
                    + "points, so it maps the conjugate subspace to itself."),
            Definition("complexification", "complexify",
                "The complexification of a real subrepresentation",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        OpenBracket, Fn("Fintype", Y), CloseBracket, Open, U, Colon, Sub(Op("Sub"), G), Open,
                        Sup(Reals, Y), Close, Close, Comma),
                    Indent(Sub(U, Complexes), Eq, OpenBrace, f, Sp, InMacro, Sp, Sup(Complexes, Y), Sp, Mid, Sp,
                        Re, Sp, f, Sp, InMacro, Sp, U, Sp, Land, Sp, Op("Im"), f, Sp, InMacro, Sp, U,
                        CloseBrace)),
                "These are the functions p + i q with p and q in U. The complex dimension of U_C equals "
                    + "the real dimension of U."),
            Theorem("complexification-of-irreducible-summands", "isIrreducible_iff_complexify",
                "An irreducible summand stays irreducible or splits into two conjugates",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        OpenBracket, Fn("Fintype", Y), CloseBracket, Open, U, Colon, Sub(Op("Sub"), G), Open,
                        Sup(Reals, Y), Close, Close, Comma),
                    Indent(Fn("IsRealType", Sub(U, Complexes)), Sp, Land, Open, U, Say("is", "irreducible"), Sp,
                        Leftrightarrow, Sp, Sub(U, Complexes), Say("is", "irreducible")),
                    Indent(Indent(Lor, Open, Exists, Sp, T, Sp, InMacro, Sp, Sub(Op("Sub"), G), Open, Sup(Complexes,
                        Y), Close, Comma, SemiSpace, T, Say("is", "irreducible"), Sp, Land, Sp, Neg, Sp,
                        Fn("IsRealType", T))),
                    Indent(Indent(Indent(Land, Open, Forall, Sp, f, Sp, InMacro, Sp, T, Comma, SemiSpace, f, Sp,
                        InMacro, Sp, Seq(Overline, Grp(T)), Sp, Rightarrow, Sp, f, Eq, D(0), Close, Land, Sp, T,
                        Plus, Seq(Overline, Grp(T)), Eq, Sub(U, Complexes), Close, Close)))), AssessedProvenance.FromRepo(),
                "A basis of U over the real numbers is a basis of U_C over the complex numbers, and in "
                    + "this basis G acts on U_C by real matrices. So U_C is of real type for every U, "
                    + "irreducible or not.",
                "Suppose that U is irreducible and that U_C contains an irreducible subrepresentation T different from U_C. The "
                    + "sum of T and its conjugate and their intersection are both closed under conjugation, "
                    + "so they come from real subrepresentations of U, and irreducibility of U leaves only "
                    + "zero and U. Hence the intersection is zero and the sum is U_C. If T were of real type, "
                    + "a real form of T would give a proper nonzero subrepresentation of U.",
                "In the other direction, a nonzero subrepresentation P of U with P different from U has "
                    + "a complexification between zero and U_C. This is impossible if U_C is irreducible. In "
                    + "the second case P_C would be a complement of the conjugate of T in U_C and therefore "
                    + "isomorphic to T. But P_C is of real type and T is not.",
                "In the second case it matters that T is not of real type. For the trivial group acting "
                    + "on two points, U = R^Y is not irreducible, but C^Y is the sum of the line through (1, "
                    + "i) and its conjugate. This example was checked by hand and is not compiled in Lean.",
                "The pieces T and its conjugate can be isomorphic. This happens for the quaternion "
                    + "group with eight elements acting on itself by multiplication, where a real summand of "
                    + "dimension four splits into two copies of the two-dimensional representation. This "
                    + "example was checked by hand and is not compiled in Lean.",
                "For finite groups this dichotomy is classical. A textbook account of the three types and "
                    + "of real representations is Section 13.2 of J.-P. Serre, Linear Representations of "
                    + "Finite Groups. Here G may be infinite.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength")),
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

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
