using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class ExtremalRealizationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization.";

    private static readonly Formula
        A = F.Id("A"), e = F.Id("e"), G = F.Id("G"), K = F.Id("K"), m = F.Id("m"), r = F.Id("r"),
        s = F.Id("s"), v = F.Id("v"), X = F.Id("X"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every group of type A or B with an abelian group of odd order is the automorphism group of an "
        + "extremal matrix, and a transitive permutation group preserves an extremal matrix exactly when it "
        + "embeds in one of these groups.",
        H("Extremal Matrices with a Prescribed Symmetry Group"),
        Blocks(
            Paragraph(Text("A real symmetric matrix on 2^r m points, m odd, with a transitive symmetry group is "
                + "extremal if every vertex sees 2^r (m+1)/2 dimensions, the largest possible number. Its "
                + "automorphism group is of type A or of type B. This section shows that all groups of both "
                + "types occur, and that they describe all transitive groups that preserve an extremal "
                + "matrix.")),
            Paragraph(Text("Type A consists of the maps that send (u,e) to (a + u, b + e) or to (a - u, b + e), where "
                + "u and a are in an abelian group A and e and b are vectors of bits. In type B the sign is "
                + "determined by the first bit of b.")),
            Paragraph(Text("The matrices are found in two steps. Fourier inversion on A x F_2^r gives a "
                + "translation-invariant matrix with as many different eigenvalues as possible. Its symmetry "
                + "group may be larger than wanted. A small multiple of a second invariant matrix is then "
                + "added. It separates the entries that the first one confuses, and it is so small that no "
                + "visible dimension is lost.")),
            Theorem("every-type-is-realised", "exists_extremal",
                "Every group of type A or B is an automorphism group",
                Rows(
                    Seq(Forall, Open, A, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", A),
                        CloseBracket, OpenBracket, Fn("Fintype", A), CloseBracket, OpenBracket,
                        Fn("DecidableEq", A), CloseBracket, Comma, SemiSpace, Lvert, Sp, A, Rvert, Sp, Say("is",
                        "odd"), Sp, Rightarrow),
                    Indent(Open, Forall, Sp, r, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp, K, Sp,
                        InMacro, Sp, Sup(Reals, Seq(Open, A, Times, Sp, Sup(Sub(Field, D(2)), r), Close, Times,
                        Open, A, Times, Sp, Sup(Sub(Field, D(2)), r), Close)), Comma, SemiSpace, Open, Forall,
                        Sp, x, Comma, y, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, K, Open, y, Comma,
                        x, Close, Close),
                    Indent(Indent(Land, Sp, Fn("Aut", K), Eq, Fn("typeA", A, r), Sp, Land, Open, Forall, Sp, x,
                        Comma, SemiSpace, D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Eq, Sup(D(2), r), Cdot,
                        Open, Lvert, Sp, A, Rvert, Plus, D(1), Close, Close, Close)),
                    Indent(Land, Open, Forall, Sp, s, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp,
                        K, Sp, InMacro, Sp, Sup(Reals, Seq(Open, A, Times, Sp, Sup(Sub(Field, D(2)), Seq(s,
                        Plus, D(1))), Close, Times, Open, A, Times, Sp, Sup(Sub(Field, D(2)), Seq(s, Plus,
                        D(1))), Close)), Comma, SemiSpace, Open, Forall, Sp, x, Comma, y, Comma, SemiSpace, K,
                        Open, x, Comma, y, Close, Eq, K, Open, y, Comma, x, Close, Close),
                    Indent(Indent(Land, Sp, Fn("Aut", K), Eq, Fn("typeB", A, s), Sp, Land, Open, Forall, Sp, x,
                        Comma, SemiSpace, D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Eq, Sup(D(2), Seq(s, Plus,
                        D(1))), Cdot, Open, Lvert, Sp, A, Rvert, Plus, D(1), Close, Close, Close))), AssessedProvenance.FromRepo(),
                "The variables x and y run over the points of the respective matrix, and Aut(K) is the "
                    + "group of all permutations that preserve K. The theorem gives equality with this group, "
                    + "not only a group contained in it.",
                "Linear independence of the vectors delta_x, K delta_x, K^2 delta_x and so on survives "
                    + "small changes of K, so the visible dimension cannot drop under a small perturbation. "
                    + "It cannot grow either, because it already has the largest value. For type B the added "
                    + "matrix is invariant under the multiplications of the generalised dihedral group from "
                    + "one side only, which removes the independent sign change of type A.",
                "The order of A has to be odd. For the group with two elements and r = 0 the condition "
                    + "would read 2 v = 3. This example was checked by hand and is not compiled in Lean."),
            Theorem("groups-with-extremal-matrices", "admits_extremal_iff",
                "Which transitive groups preserve an extremal matrix",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Fn("Subgroup",
                        Fn("Sym", X)), Close, Open, r, Comma, m, Colon, Naturals, Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Sp, m, Say("is", "odd"),
                        Sp, Land, Sp, Lvert, Sp, X, Rvert, Eq, Sup(D(2), r), Cdot, Sp, m, Sp, Rightarrow),
                    Indent(Open, Open, Exists, Sp, K, Sp, InMacro, Sp, Sup(Reals, Seq(X, Times, Sp, X)), Comma,
                        SemiSpace, Open, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open,
                        x, Comma, y, Close, Eq, K, Open, y, Comma, x, Close, Close, Land, Sp, G, Subseteq, Sp,
                        Fn("Aut", K), Sp, Land, Open, Forall, Sp, x, Sp, InMacro, Sp, X, Comma, SemiSpace, D(2),
                        Cdot, Sp, Sub(v, x), Open, K, Close, Eq, Sup(D(2), r), Cdot, Open, m, Plus, D(1), Close,
                        Close, Close),
                    Indent(Leftrightarrow, Sp, Exists, Sp, A, Comma, SemiSpace, A, Say("is", "an", "abelian",
                        "group"), Sp, Land, Sp, Lvert, Sp, A, Rvert, Eq, m),
                    Indent(Indent(Land, Open, Open, Exists, Sp, e, Colon, X, To, Sp, A, Times, Sp,
                        Sup(Sub(Field, D(2)), r), Comma, SemiSpace, e, Say("is", "bijective"), Sp, Land, Open,
                        Forall, Sp, SigmaLower, Sp, InMacro, Sp, G, Comma, SemiSpace, e, Circ, Sp, SigmaLower,
                        Sp, Circ, Sp, Sup(e, Seq(Minus, D(1))), Sp, InMacro, Sp, Fn("typeA", A, r), Close,
                        Close)),
                    Indent(Indent(Lor, Open, Exists, Sp, s, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, r, Eq,
                        s, Plus, D(1), Land, Sp, Exists, Sp, e, Colon, X, To, Sp, A, Times, Sp, Sup(Sub(Field,
                        D(2)), Seq(s, Plus, D(1))), Comma, SemiSpace, e, Say("is", "bijective"), Sp, Land, Open,
                        Forall, Sp, SigmaLower, Sp, InMacro, Sp, G, Comma, SemiSpace, e, Circ, Sp, SigmaLower,
                        Sp, Circ, Sp, Sup(e, Seq(Minus, D(1))), Sp, InMacro, Sp, Fn("typeB", A, s), Close,
                        Close, Close, Close))), AssessedProvenance.FromRepo(),
                "So a transitive group preserves an extremal matrix exactly when some labelling of the "
                    + "points turns it into a subgroup of type A or of type B. The labels do not have to "
                    + "respect any structure on X other than this.",
                "Not every transitive group has this property. The maps that send x to a x + b on Z/5 "
                    + "with a not zero form a transitive group with 20 elements. The groups for m = 5 and r = "
                    + "0 have 10 elements, so no invariant symmetric matrix lets a vertex see 3 dimensions. "
                    + "In fact all entries off the diagonal are then equal.",
                "Transitivity and oddness are needed. Let a permutation of order three move the points "
                    + "1, 2 and 3 of five points in a cycle, and let K have the entries K(i,4) = K(4,i) = "
                    + "K(i,5) = K(5,i) = 1 for i at most 3, K(4,5) = K(5,4) = 1, K(5,5) = 2 and zeros "
                    + "elsewhere. This matrix is invariant and every point sees 3 dimensions, but a group of "
                    + "type A on five points has 10 elements and hence no element of order three. The cycle "
                    + "of length four is preserved by 8 permutations, and its vertices see 3 dimensions, the "
                    + "value of the formula for r = 1 and m = 2, but the groups of both types then have 4 "
                    + "elements. These examples were checked by hand and are not compiled in Lean.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalActions")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Field => Seq(Mathbb, Grp(F.Id("F")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
