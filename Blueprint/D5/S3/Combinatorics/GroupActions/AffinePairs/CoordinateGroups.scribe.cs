using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupActions.AffinePairs;

internal sealed class CoordinateGroupsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.";

    private static readonly LibraryNoteRef VanDam =
        LibraryNoteRef.Create("D5/L/Hamming/vandamkoolentanaka2016distanceregular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For affine maps that scale every coordinate separately, the orbit of a pair of points is "
            + "given by the set of coordinates where the two points agree. If the coordinates may also "
            + "be permuted, only the Hamming distance remains.",
        H("Affine Groups with Diagonal and Monomial Linear Part"),
        Blocks(
            Paragraph(
                Text("The words of length "),
                M(F.Id("n")),
                Text(" over a set "),
                M(F.Id("K")),
                Text(" are written as functions "),
                M(F.Id("x"), Sp, Colon, Sp, Iota, Sp, To, Sp, F.Id("K")),
                Text(", where "),
                M(Iota),
                Text(" is a set of "),
                M(F.Id("n")),
                Text(" coordinates. Let "),
                M(F.Id("K")),
                Text(" be a field. Three groups of affine maps on "),
                M(F.Id("K"), Caret, Grp(Iota)),
                Text(" are natural. In the smallest one the linear part multiplies all coordinates by "
                    + "one scalar. In the second one every coordinate has its own scalar. In the third "
                    + "one the coordinates may also be permuted. How many orbits do these groups have on "
                    + "the pairs of points, and what does the orbit of a pair remember?")),
            Paragraph(
                Text("The affine group with linear part "),
                M(F.Id("H")),
                Text(" is "),
                M(Op("Aff"), Open, F.Id("H"), Comma, Sp, F.Id("V"), Close),
                Text(", the group of the maps "),
                M(F.Id("w"), Sp, Mapsto, Sp, F.Id("h"), F.Id("w"), Sp, Plus, Sp, F.Id("t")),
                Text(" from "),
                Ref("D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup"),
                Text(". The group of nonzero elements of "),
                M(F.Id("K")),
                Text(" is "),
                M(F.Id("K"), Caret, Grp(Star)),
                Text(". The Hamming distance "),
                M(Op("dist"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close),
                Text(" is the number of coordinates "),
                M(F.Id("i")),
                Text(" with "),
                M(F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Neq, Sp, F.Id("y"), Underscore, Grp(F.Id("i"))),
                Text(". If a group "),
                M(F.Id("G")),
                Text(" acts on a set "),
                M(F.Id("X")),
                Text(", then "),
                M(Op("orbit"), Open, F.Id("G"), Comma, Sp, F.Id("x"), Close),
                Text(" is the orbit of "),
                M(F.Id("x")),
                Text(" and "),
                M(Op("orbits"), Open, F.Id("G"), Comma, Sp, F.Id("X"), Close),
                Text(" is the set of all orbits. Finally "),
                M(Lvert, Sp, F.Id("X"), Sp, Rvert),
                Text(" is the number of elements of "),
                M(F.Id("X")),
                Text(", read as "),
                M(D(0)),
                Text(" if "),
                M(F.Id("X")),
                Text(" is infinite.")),
            Paragraph(
                Text("The group of scalars is covered by "),
                Ref("D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts_of_free"),
                Text(". If "),
                M(F.Id("K")),
                Text(" has "),
                M(F.Id("q")),
                Text(" elements and "),
                M(F.Id("n"), Sp, Geq, Sp, D(1)),
                Text(", it has "),
                M(
                    D(1), Sp, Plus, Sp, Open, F.Id("q"), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1), Close,
                    Slash, Open, F.Id("q"), Sp, Minus, Sp, D(1), Close),
                Text(" orbits.")),
            Theorem("affine-pairs-diagonal-pairs", "diagonal_pairs", "One scalar for every coordinate",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, Sp, Iota, Sp, Colon, Sp, Op("Type"), Close, SemiSpace,
                        OpenBracket, Op("DivisionRing"), Open, F.Id("K"), Close, CloseBracket, SemiSpace,
                        OpenBracket, Op("Fintype"), Open, Iota, Close, CloseBracket, Comma, Sp, SemiSpace,
                        Op("with"), SemiSpace, F.Id("G"), Sp, Eq, Sp, Op("Aff"), Open, Open, F.Id("K"), Caret,
                        Grp(Star), Close, Caret, Grp(Iota), Comma, Sp, F.Id("K"), Caret, Grp(Iota), Close,
                        Comma, Sp, SemiSpace, F.Id("q"), Sp, Eq, Sp, Lvert, Sp, F.Id("K"), Sp, Rvert, Sp, Comma,
                        Sp, SemiSpace, F.Id("n"), Sp, Eq, Sp, Lvert, Sp, Iota, Sp, Rvert, Sp, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("K"), Caret,
                        Grp(Iota), Comma, Sp, SemiSpace, Op("orbit"), Open, F.Id("G"), Comma, Sp, Open,
                        F.Id("x"), Comma, Sp, F.Id("y"), Close, Close, Sp, Eq, Sp, OpenBrace, Sp, Open,
                        F.Id("x"), Apos, Comma, Sp, F.Id("y"), Apos, Close, Sp, Mid, Sp, Forall, Sp, F.Id("i"),
                        Sp, InMacro, Sp, Iota, Comma, Sp, SemiSpace, Open, F.Id("x"), Apos, Underscore,
                        Grp(F.Id("i")), Sp, Eq, Sp, F.Id("y"), Apos, Underscore, Grp(F.Id("i")), Sp,
                        Leftrightarrow, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("y"),
                        Underscore, Grp(F.Id("i")), Close, Sp, CloseBrace, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp,
                        F.Id("K"), Caret, Grp(Iota), Comma, Sp, SemiSpace, Lvert, Sp, Op("orbit"), Open,
                        F.Id("G"), Comma, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Close, Sp, Rvert,
                        Sp, Eq, Sp, F.Id("q"), Caret, Grp(F.Id("n")), Sp, Cdot, Sp, Open, F.Id("q"), Sp, Minus,
                        Sp, D(1), Close, Caret, Grp(Op("dist"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close),
                        Close),
                    Row(1,
                        Land, Sp, SemiSpace, Lvert, Sp, Op("orbits"), Open, F.Id("G"), Comma, Sp, F.Id("K"),
                        Caret, Grp(Iota), Sp, Times, Sp, F.Id("K"), Caret, Grp(Iota), Close, Sp, Rvert, Sp, Eq,
                        Sp, D(2), Caret, Grp(F.Id("n"))),
                    Row(1,
                        Land, Sp, SemiSpace, Lvert, Sp, F.Id("G"), Sp, Rvert, Sp, Eq, Sp, Open, F.Id("q"), Sp,
                        Minus, Sp, D(1), Close, Caret, Grp(F.Id("n")), Sp, Cdot, Sp, F.Id("q"), Caret,
                        Grp(F.Id("n")))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The orbit remembers the set of coordinates where the two points agree, and "
                        + "nothing else. The number of orbits does not depend on "),
                    M(F.Id("K")),
                    Text(". If "),
                    M(F.Id("K")),
                    Text(" is infinite, "),
                    M(F.Id("q"), Sp, Eq, Sp, D(0)),
                    Text(" and "),
                    M(F.Id("q"), Sp, Minus, Sp, D(1)),
                    Text(" is read as "),
                    M(D(0)),
                    Text(".")),
                Paragraph(
                    Text("By "),
                    Ref("D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff"),
                    Text(" only the difference "),
                    M(F.Id("d"), Sp, Eq, Sp, F.Id("x"), Sp, Minus, Sp, F.Id("y")),
                    Text(" matters. Two vectors lie in one orbit of "),
                    M(Open, F.Id("K"), Caret, Grp(Star), Close, Caret, Grp(Iota)),
                    Text(" exactly if they have the same zero coordinates."))),
            Definition("affine-pairs-monomialgroup", "monomialGroup", "The monomial group",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, Sp, Iota, Sp, Colon, Sp, Op("Type"), Close, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma),
                    Row(1,
                        Op("Mon"), Open, F.Id("K"), Comma, Sp, Iota, Close, Sp, Eq, Sp, OpenBrace, Sp,
                        F.Id("g"), Sp, InMacro, Sp, Op("GL"), Open, F.Id("K"), Caret, Grp(Iota), Close, Sp, Mid,
                        Sp, Exists, Sp, F.Id("u"), Sp, InMacro, Sp, Open, F.Id("K"), Caret, Grp(Star), Close,
                        Caret, Grp(Iota), Comma, Sp, SemiSpace, Exists, Sp, SigmaLower, Sp, InMacro, Sp,
                        Op("Perm"), Open, Iota, Close, Comma, Sp, SemiSpace, Forall, Sp, F.Id("w"), Sp, InMacro,
                        Sp, F.Id("K"), Caret, Grp(Iota), Comma, Sp, SemiSpace, Forall, Sp, F.Id("i"), Sp,
                        InMacro, Sp, Iota, Comma, Sp, SemiSpace, F.Id("g"), Open, F.Id("w"), Close, Underscore,
                        Grp(F.Id("i")), Sp, Eq, Sp, F.Id("u"), Underscore, Grp(F.Id("i")), F.Id("w"),
                        Underscore, Grp(SigmaLower, Open, F.Id("i"), Close), Sp, CloseBrace)),
                Paragraph(
                    Text("If the coordinates are numbered from "),
                    M(D(1)),
                    Text(" to "),
                    M(F.Id("n")),
                    Text(", these are the maps given by matrices with exactly one nonzero entry in "
                        + "every row and in every column."))),
            Theorem("affine-pairs-monomial-pairs",
                "monomial_pairs", "Scalars and permutations of the coordinates",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, Sp, Iota, Sp, Colon, Sp, Op("Type"), Close, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, SemiSpace, OpenBracket,
                        Op("Fintype"), Open, Iota, Close, CloseBracket, Comma, Sp, SemiSpace, Op("with"),
                        SemiSpace, F.Id("G"), Sp, Eq, Sp, Op("Aff"), Open, Op("Mon"), Open, F.Id("K"), Comma,
                        Sp, Iota, Close, Comma, Sp, F.Id("K"), Caret, Grp(Iota), Close, Comma, Sp, SemiSpace,
                        F.Id("q"), Sp, Eq, Sp, Lvert, Sp, F.Id("K"), Sp, Rvert, Sp, Comma, Sp, SemiSpace,
                        F.Id("n"), Sp, Eq, Sp, Lvert, Sp, Iota, Sp, Rvert, Sp, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("K"), Caret,
                        Grp(Iota), Comma, Sp, SemiSpace, Op("orbit"), Open, F.Id("G"), Comma, Sp, Open,
                        F.Id("x"), Comma, Sp, F.Id("y"), Close, Close, Sp, Eq, Sp, OpenBrace, Sp, Open,
                        F.Id("x"), Apos, Comma, Sp, F.Id("y"), Apos, Close, Sp, Mid, Sp, Op("dist"), Open,
                        F.Id("x"), Apos, Comma, Sp, F.Id("y"), Apos, Close, Sp, Eq, Sp, Op("dist"), Open,
                        F.Id("x"), Comma, Sp, F.Id("y"), Close, Sp, CloseBrace, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp,
                        F.Id("K"), Caret, Grp(Iota), Comma, Sp, SemiSpace, Lvert, Sp, Op("orbit"), Open,
                        F.Id("G"), Comma, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Close, Sp, Rvert,
                        Sp, Eq, Sp, F.Id("q"), Caret, Grp(F.Id("n")), Sp, Cdot, Sp, Open, Op("binom"), Open,
                        F.Id("n"), Comma, Sp, Op("dist"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Close,
                        Sp, Cdot, Sp, Open, F.Id("q"), Sp, Minus, Sp, D(1), Close, Caret,
                        Grp(Op("dist"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Lvert, Sp, Op("orbits"), Open, F.Id("G"), Comma, Sp, F.Id("K"),
                        Caret, Grp(Iota), Sp, Times, Sp, F.Id("K"), Caret, Grp(Iota), Close, Sp, Rvert, Sp, Eq,
                        Sp, F.Id("n"), Sp, Plus, Sp, D(1)),
                    Row(1,
                        Land, Sp, SemiSpace, Lvert, Sp, F.Id("G"), Sp, Rvert, Sp, Eq, Sp, Open, F.Id("q"), Sp,
                        Minus, Sp, D(1), Close, Caret, Grp(F.Id("n")), Sp, Cdot, Sp, F.Id("n"), Bang, Sp, Cdot,
                        Sp, F.Id("q"), Caret, Grp(F.Id("n")))),
                AssessedProvenance.FromRepo(VanDam),
                Paragraph(
                    Text("The Hamming graph has the words as vertices, and two words are joined if they "
                        + "differ in one coordinate. By the first line its automorphisms permute the "
                        + "pairs at every fixed distance transitively. This property of the Hamming "
                        + "graphs is well known under the name distance-transitive. The theorem adds "
                        + "that affine maps with monomial linear part suffice if the alphabet is a "
                        + "field. It also gives the sizes.")),
                Paragraph(
                    Text("A difference "),
                    M(F.Id("d")),
                    Text(" can be moved by a permutation and by scalars to every vector with the same "
                        + "number of nonzero coordinates. There are "),
                    M(
                        Op("binom"), Open, F.Id("n"), Comma, Sp, F.Id("m"), Close, Sp, Cdot, Sp, Open,
                        F.Id("q"), Sp, Minus, Sp, D(1), Close, Caret, Grp(F.Id("m"))),
                    Text(" vectors with "),
                    M(F.Id("m")),
                    Text(" nonzero coordinates."))),
            Theorem("affine-pairs-closure-homotheties", "closure_homotheties", "The homotheties of one ratio",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, Sp, Iota, Sp, Colon, Sp, Op("Type"), Close, SemiSpace,
                        OpenBracket, Op("DivisionRing"), Open, F.Id("K"), Close, CloseBracket, Open, F.Id("c"),
                        Sp, InMacro, Sp, F.Id("K"), Caret, Grp(Star), Close, Comma, Sp, SemiSpace, F.Id("c"),
                        Sp, Neq, Sp, D(1), Sp, Rightarrow),
                    Row(1,
                        Op("closure"), Open, OpenBrace, Sp, F.Id("w"), Sp, Mapsto, Sp, F.Id("c"), Open,
                        F.Id("w"), Sp, Minus, Sp, F.Id("a"), Close, Sp, Plus, Sp, F.Id("a"), Sp, Mid, Sp,
                        F.Id("a"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(Iota), Sp, CloseBrace, Close, Sp, Eq,
                        Sp, Op("Aff"), Open, Op("powers"), Open, F.Id("c"), Close, Comma, Sp, F.Id("K"), Caret,
                        Grp(Iota), Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The map "),
                    M(
                        F.Id("w"), Sp, Mapsto, Sp, F.Id("c"), Open, F.Id("w"), Sp, Minus, Sp, F.Id("a"), Close,
                        Sp, Plus, Sp, F.Id("a")),
                    Text(" is the homothety with ratio "),
                    M(F.Id("c")),
                    Text(" and centre "),
                    M(F.Id("a")),
                    Text(". The group "),
                    M(Op("powers"), Open, F.Id("c"), Close),
                    Text(" contains all powers of "),
                    M(F.Id("c")),
                    Text(" with integer exponents. Neither "),
                    M(F.Id("K")),
                    Text(" nor the number of coordinates has to be finite. For "),
                    M(F.Id("c"), Sp, Eq, Sp, D(1)),
                    Text(" every homothety is the identity, so the condition "),
                    M(F.Id("c"), Sp, Neq, Sp, D(1)),
                    Text(" is needed if there is a coordinate.")),
                Paragraph(
                    Text("Every vector "),
                    M(F.Id("t")),
                    Text(" has the form "),
                    M(Minus, Sp, Open, F.Id("c"), F.Id("a"), Close, Sp, Plus, Sp, F.Id("a")),
                    Text(" with "),
                    M(
                        F.Id("a"), Sp, Eq, Sp, Open, D(1), Sp, Minus, Sp, F.Id("c"), Close, Caret,
                        Grp(Sp, Minus, Sp, D(1)), F.Id("t")),
                    Text(". So the group contains all translations, by "),
                    Ref("D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_closure_recentred"),
                    Text(". If the powers of "),
                    M(F.Id("c")),
                    Text(" are all nonzero scalars, the homotheties generate "),
                    M(
                        Op("Aff"), Open, F.Id("K"), Caret, Grp(Star), Comma, Sp, F.Id("K"), Caret, Grp(Iota),
                        Close),
                    Text(", the smallest of the three groups above."))),
            Theorem("affine-pairs-closure-homotheties-coordinates",
                "closure_homotheties_coordinates", "Generators of the larger groups",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, Sp, Iota, Sp, Colon, Sp, Op("Type"), Close, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, SemiSpace, OpenBracket,
                        Op("Finite"), Open, Iota, Close, CloseBracket, Open, F.Id("c"), Sp, InMacro, Sp,
                        F.Id("K"), Caret, Grp(Star), Close, Comma, Sp, SemiSpace, F.Id("c"), Sp, Neq, Sp, D(1),
                        Sp, Rightarrow, Sp, Op("powers"), Open, F.Id("c"), Close, Sp, Eq, Sp, F.Id("K"), Caret,
                        Grp(Star), Sp, Rightarrow),
                    Row(1,
                        Op("closure"), Open, F.Id("A"), Sp, Cup, Sp, F.Id("B"), Close, Sp, Eq, Sp, Op("Aff"),
                        Open, Open, F.Id("K"), Caret, Grp(Star), Close, Caret, Grp(Iota), Comma, Sp, F.Id("K"),
                        Caret, Grp(Iota), Close),
                    Row(1,
                        Land, Sp, SemiSpace, Op("closure"), Open, F.Id("A"), Sp, Cup, Sp, Open, F.Id("B"), Sp,
                        Cup, Sp, F.Id("P"), Close, Close, Sp, Eq, Sp, Op("Aff"), Open, Op("Mon"), Open,
                        F.Id("K"), Comma, Sp, Iota, Close, Comma, Sp, F.Id("K"), Caret, Grp(Iota), Close),
                    Row(1,
                        Op("where"), SemiSpace, F.Id("A"), Sp, Eq, Sp, OpenBrace, Sp, F.Id("w"), Sp, Mapsto, Sp,
                        F.Id("c"), Open, F.Id("w"), Sp, Minus, Sp, F.Id("a"), Close, Sp, Plus, Sp, F.Id("a"),
                        Sp, Mid, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(Iota), Sp, CloseBrace,
                        Comma, Sp, SemiSpace, F.Id("B"), Sp, Eq, Sp, OpenBrace, Sp, F.Id("w"), Sp, Mapsto, Sp,
                        Op("update"), Open, F.Id("w"), Comma, Sp, F.Id("i"), Comma, Sp, F.Id("c"), F.Id("w"),
                        Underscore, Grp(F.Id("i")), Close, Sp, Mid, Sp, F.Id("i"), Sp, InMacro, Sp, Iota, Sp,
                        CloseBrace, Comma, Sp, SemiSpace, F.Id("P"), Sp, Eq, Sp, OpenBrace, Sp, F.Id("w"), Sp,
                        Mapsto, Sp, F.Id("w"), Sp, Circ, Sp, SigmaLower, Sp, Mid, Sp, SigmaLower, Sp, InMacro,
                        Sp, Op("Perm"), Open, Iota, Close, Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(F.Id("A")),
                    Text(" consists of the homotheties with ratio "),
                    M(F.Id("c")),
                    Text(". A map in "),
                    M(F.Id("B")),
                    Text(" multiplies the coordinate "),
                    M(F.Id("i")),
                    Text(" by "),
                    M(F.Id("c")),
                    Text(" and fixes the other coordinates. A map in "),
                    M(F.Id("P")),
                    Text(" permutes the coordinates.")),
                Paragraph(
                    Text("Every finite field with more than two elements contains such a scalar "),
                    M(F.Id("c")),
                    Text(", and no infinite field does. Both conditions on "),
                    M(F.Id("c")),
                    Text(" are needed if there is a coordinate.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
