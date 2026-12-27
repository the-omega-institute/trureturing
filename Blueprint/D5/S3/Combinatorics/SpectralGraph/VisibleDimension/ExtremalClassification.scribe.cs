using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class ExtremalClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification.";

    private static readonly Formula
        A = F.Id("A"), K = F.Id("K"), m = F.Id("m"), r = F.Id("r"), s = F.Id("s"), v = F.Id("v"),
        X = F.Id("X"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If the automorphism group of a real symmetric matrix is transitive on 2^r m points, with m odd, "
        + "and a vertex sees the largest possible number of dimensions, the automorphism group belongs to one "
        + "of two explicit families.",
        H("Symmetry Groups of Extremal Matrices"),
        Blocks(
            Paragraph(Text("Let K be a real symmetric matrix with rows and columns indexed by a finite set X with 2^r "
                + "m elements, m odd. If the group Aut(K) of permutations that preserve K is transitive, no "
                + "vertex sees more than 2^r (m+1)/2 dimensions. The matrix is called extremal if this value "
                + "is reached. This section answers which symmetry groups extremal matrices have.")),
            Paragraph(Text("There are two families. Both act on the points (u,e) with u in an abelian group A of order "
                + "m and e a vector of bits. A group of type A consists of the maps that send (u,e) to (a + "
                + "u, b + e) or to (a - u, b + e), with all a, b and both signs. In a group of type B the "
                + "sign is tied to the first bit of b. Type B is a generalised dihedral group times a group "
                + "of bit vectors, acting on itself by multiplication.")),
            Paragraph(Text("For three points the only possibility is type A with A of order three and no bits, which "
                + "is the group of all six permutations. Indeed a symmetric matrix on three points with a "
                + "transitive symmetry group has equal diagonal entries and equal off-diagonal entries.")),
            Theorem("classification-of-extremal-matrices", "extremal_classification",
                "Classification of the symmetry groups",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Open, r, Comma, m, Colon, Naturals, Close, Open, x, Colon, X,
                        Close, Comma, SemiSpace, Open, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma,
                        SemiSpace, K, Open, x, Comma, y, Close, Eq, K, Open, y, Comma, x, Close, Close, Land,
                        Open, Fn("Aut", K), Say("acts", "transitively", "on"), X, Close),
                    Indent(Land, Sp, m, Say("is", "odd"), Sp, Land, Sp, Lvert, Sp, X, Rvert, Eq, Sup(D(2), r),
                        Cdot, Sp, m, Sp, Land, Sp, D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Eq, Sup(D(2), r),
                        Cdot, Open, m, Plus, D(1), Close, Rightarrow),
                    Indent(Exists, Sp, A, Comma, SemiSpace, A, Say("is", "an", "abelian", "group"), Sp, Land,
                        Sp, Lvert, Sp, A, Rvert, Eq, m),
                    Indent(Indent(Land, Open, Fn("PermIso", Fn("Aut", K), Fn("typeA", A, r)), Sp, Lor, Open,
                        Exists, Sp, s, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, r, Eq, s, Plus, D(1), Land,
                        Sp, Fn("PermIso", Fn("Aut", K), Fn("typeB", A, s)), Close, Close))), AssessedProvenance.FromRepo(),
                "PermIso means that a relabelling of the points turns one permutation group into the "
                    + "other. For m = 1 both types are the group of translations of F_2^r. For m at least "
                    + "three they are different, with 2^(r+1) m and 2^r m elements.",
                "Equality in the bound means that K has 2^r simple eigenvalues and that all others are "
                    + "double. Every automorphism therefore acts on each eigenspace, a line or a plane, as a "
                    + "rotation or a reflection. The automorphisms that act on all of them with determinant "
                    + "one form an abelian group of order m, and this is A. The simple eigenvalues produce "
                    + "2^r homomorphisms from Aut(K) to {1,-1}, and on every orbit of their common kernel "
                    + "exactly one element of A moves a given point to a given point.",
                "Every automorphism commutes with all elements of A or inverts all of them. If the "
                    + "automorphisms that commute with A already act transitively, Aut(K) is of type A. "
                    + "Otherwise they form a subgroup of index two, and Aut(K) is of type B.",
                "None of the assumptions can be left out. The cycle of length four has r = 1 and m = 2, "
                    + "its vertices see 3 dimensions, which is the value of the formula, and its automorphism "
                    + "group has 8 elements, while both types with two elements in A have 4. In the path with "
                    + "three vertices the middle vertex sees 2 dimensions, the largest value for m = 3, but "
                    + "Aut(K) has only 2 elements and is not transitive. The function k(z) = sin(2 pi z/5) + "
                    + "sin(4 pi z/5) on Z/5 gives a matrix k(y - x) that is not symmetric. Its vertices see 3 "
                    + "dimensions, and its automorphism group consists of the five rotations alone. These "
                    + "examples were checked by hand and are not compiled in Lean.",
                "The conclusion does not characterise extremal matrices. The zero matrix on three "
                    + "points has all six permutations as automorphisms, a group of type A, and each vertex "
                    + "sees one dimension.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters")),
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

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
