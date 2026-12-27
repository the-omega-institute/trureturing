using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class EquivariantTuplesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Orthogonality/EquivariantTuples.";

    private static readonly LibraryNoteRef Scalars =
        LibraryNoteRef.Create("D5/L/LieTheory/villaretal2021scalars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A map that assigns a vector to m independent vectors of an oriented Euclidean space of "
            + "dimension m + 1 commutes with all rotations exactly when its value is a combination of "
            + "the arguments and of their normal with coefficients that depend only on the inner "
            + "products of the arguments. It then commutes with all isometries exactly when the "
            + "coefficient of the normal is zero.",
        H("Maps of several vectors that commute with rotations"),
        Blocks(
            Paragraph(
                Text("Take two vectors in three-space and form a third vector from them. If the recipe "
                    + "uses only the geometry of the space, then turning the two arguments turns the "
                    + "result in the same way. Sums and multiples have this property, and so has the "
                    + "cross product. A mirror tells them apart. A reflection carries "),
                M(F.Id("x"), Plus, F.Id("y")),
                Text(" to the sum of the mirror images, but it carries "),
                M(F.Id("x"), Sp, Times, Sp, F.Id("y")),
                Text(" to the negative of the cross product of the mirror images.")),
            Paragraph(
                Text("The theorems below say that this is the complete picture in every dimension. Let "),
                M(F.Id("E")),
                Text(" be a Euclidean space of dimension "),
                M(F.Id("m"), Plus, D(1)),
                Text(" and let "),
                M(
                    F.Id("x"), Eq, Open, F.Id("x"), Underscore, Grp(D(1)), Comma, Dot, Dot, Dot, Comma,
                    F.Id("x"), Underscore, Grp(F.Id("m")), Close),
                Text(" be linearly independent. A map that respects rotations returns a combination of "),
                M(
                    F.Id("x"), Underscore, Grp(D(1)), Comma, Dot, Dot, Dot, Comma, F.Id("x"), Underscore,
                    Grp(F.Id("m"))),
                Text(" and of one further vector, the normal of the tuple. The coefficients are "
                    + "functions of the inner products of the arguments. The map respects reflections "
                    + "exactly when the normal does not occur.")),
            Paragraph(
                Text("A tuple is a function "),
                M(F.Id("x"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, F.Id("E")),
                Text(", where "),
                M(Op("Fin"), Open, F.Id("m"), Close),
                Text(" is a set with "),
                M(F.Id("m")),
                Text(" elements. The group of all linear isometries of "),
                M(F.Id("E")),
                Text(" onto itself is written "),
                M(Op("O"), Open, F.Id("E"), Close),
                Text(". Each of them has determinant "),
                M(D(1)),
                Text(" or "),
                M(Minus, D(1)),
                Text(", and those of determinant "),
                M(D(1)),
                Text(" are the rotations. For an isometry "),
                M(F.Id("Q")),
                Text(" the tuple "),
                M(F.Id("Q"), Sp, Circ, Sp, F.Id("x")),
                Text(" consists of the vectors "),
                M(F.Id("Q"), Open, F.Id("x"), Underscore, Grp(F.Id("i")), Close),
                Text(". The Gram matrix "),
                M(Op("Gram"), Open, F.Id("x"), Close),
                Text(" has the entries "),
                M(
                    Langle, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Comma, F.Id("x"), Underscore,
                    Grp(F.Id("j")), Rangle),
                Text(".")),
            Definition("equivariant-tuples-isodet",
                "isoDet", "Determinant of an isometry",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("E"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("NormedAddCommGroup"), Open, F.Id("E"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("InnerProductSpace"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close, Comma,
                        SemiSpace, Op("isoDet"), Open, F.Id("Q"), Close, Eq, Op("det"), Open, F.Id("Q"), Close)),
                Paragraph(
                    Text("This is the usual determinant of "),
                    M(F.Id("Q")),
                    Text(" as a linear map. In the formulas below it is written "),
                    M(Op("det"), Open, F.Id("Q"), Close),
                    Text("."))),
            Definition("equivariant-tuples-cross",
                "cross", "The normal of a tuple",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("m"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("E"), Colon,
                        Op("Type"), Close, Comma, SemiSpace, OpenBracket, Op("NormedAddCommGroup"), Open,
                        F.Id("E"), Close, CloseBracket, Comma, SemiSpace, OpenBracket, Op("InnerProductSpace"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("b"), Colon, Op("OrthonormalBasis"), Open, Op("Fin"), Open,
                        F.Id("m"), Plus, D(1), Close, Comma, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close,
                        Close, Open, F.Id("x"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, F.Id("E"),
                        Close, Comma),
                    Row(1,
                        Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Eq, Sum, Underscore,
                        Grp(F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open, F.Id("m"), Plus, D(1), Close),
                        Op("det"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Comma, F.Id("b"), Underscore,
                        Grp(F.Id("i")), Close, Sp, Cdot, Sp, F.Id("b"), Underscore, Grp(F.Id("i")))),
                Paragraph(
                    Text("Here "),
                    M(Op("det"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Comma, F.Id("v"), Close),
                    Text(" is the determinant of the vectors "),
                    M(
                        F.Id("x"), Underscore, Grp(D(1)), Comma, Dot, Dot, Dot, Comma, F.Id("x"), Underscore,
                        Grp(F.Id("m")), Comma, F.Id("v")),
                    Text(" in the coordinates given by the orthonormal basis "),
                    M(F.Id("b")),
                    Text(". The basis enters only through its orientation. In three-space with the "
                        + "standard basis, "),
                    M(
                        Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Underscore, Grp(D(1)), Comma,
                        F.Id("x"), Underscore, Grp(D(2)), Close),
                    Text(" is the cross product. In the plane it is the vector "),
                    M(F.Id("x"), Underscore, Grp(D(1))),
                    Text(" turned by a right angle."))),
            Theorem("equivariant-tuples-cross-characterization",
                "cross_characterization", "What the normal is",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("m"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("E"), Colon,
                        Op("Type"), Close, Comma, SemiSpace, OpenBracket, Op("NormedAddCommGroup"), Open,
                        F.Id("E"), Close, CloseBracket, Comma, SemiSpace, OpenBracket, Op("InnerProductSpace"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("b"), Colon, Op("OrthonormalBasis"), Open, Op("Fin"), Open,
                        F.Id("m"), Plus, D(1), Close, Comma, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close,
                        Close, Open, F.Id("x"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, F.Id("E"),
                        Close, Comma),
                    Row(1,
                        Open, Forall, Open, F.Id("v"), Colon, F.Id("E"), Close, Comma, SemiSpace, Langle,
                        Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Comma, F.Id("v"),
                        Rangle, Eq, Op("det"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Comma, F.Id("v"),
                        Close, Close),
                    Row(1,
                        Land, Sp, Vert, Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Vert,
                        Caret, Grp(D(2)), Eq, Op("det"), Open, Op("Gram"), Open, F.Id("x"), Close, Close),
                    Row(1,
                        Land, Sp, Open, Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Sp,
                        Neq, Sp, D(0), Sp, Leftrightarrow, Sp, Op("LinearIndependent"), Open, Mathbb,
                        Grp(F.Id("R")), Comma, F.Id("x"), Close, Close),
                    Row(1,
                        Land, Sp, Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close, Comma,
                        SemiSpace, Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("Q"), Sp, Circ, Sp,
                        F.Id("x"), Close, Eq, Op("det"), Open, F.Id("Q"), Close, Sp, Cdot, Sp, F.Id("Q"), Open,
                        Op("cross"), Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Close)),
                AssessedProvenance.FromRepo(Scalars),
                Paragraph(
                    Text("The first clause determines the normal. It is the vector whose inner product "
                        + "with "),
                    M(F.Id("v")),
                    Text(" is the signed volume of the box spanned by "),
                    M(
                        F.Id("x"), Underscore, Grp(D(1)), Comma, Dot, Dot, Dot, Comma, F.Id("x"), Underscore,
                        Grp(F.Id("m"))),
                    Text(" and "),
                    M(F.Id("v")),
                    Text(". In particular the normal is orthogonal to all arguments. Its length is the "
                        + "volume of the box spanned by the arguments, so it is zero exactly when they "
                        + "are dependent.")),
                Paragraph(
                    Text("The last clause contains the difference between rotations and reflections. A "
                        + "rotation carries the normal of "),
                    M(F.Id("x")),
                    Text(" to the normal of the image tuple. An isometry of determinant "),
                    M(Minus, D(1)),
                    Text(" carries it to the negative of that normal. This follows from the first "
                        + "clause, because an isometry multiplies every determinant by "),
                    M(Op("det"), Open, F.Id("Q"), Close),
                    Text("."))),
            Theorem("equivariant-tuples-exists-unique-coefficients",
                "exists_unique_coefficients", "Unique coefficients",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("m"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("E"), Colon,
                        Op("Type"), Close, Comma, SemiSpace, OpenBracket, Op("NormedAddCommGroup"), Open,
                        F.Id("E"), Close, CloseBracket, Comma, SemiSpace, OpenBracket, Op("InnerProductSpace"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("b"), Colon, Op("OrthonormalBasis"), Open, Op("Fin"), Open,
                        F.Id("m"), Plus, D(1), Close, Comma, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close,
                        Close, Open, F.Id("x"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, F.Id("E"),
                        Close, Comma),
                    Row(1,
                        Op("LinearIndependent"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("x"), Close, Sp,
                        Rightarrow, Sp, Forall, Open, F.Id("v"), Colon, F.Id("E"), Close, Comma),
                    Row(1,
                        Exists, Open, F.Id("c"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, Mathbb,
                        Grp(F.Id("R")), Close, Open, DeltaLower, Colon, Mathbb, Grp(F.Id("R")), Close, Comma),
                    Row(2,
                        F.Id("v"), Eq, Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open,
                        F.Id("m"), Close), F.Id("c"), Underscore, Grp(F.Id("i")), F.Id("x"), Underscore,
                        Grp(F.Id("i")), Plus, DeltaLower, Sp, Cdot, Sp, Op("cross"), Underscore, Grp(F.Id("b")),
                        Open, F.Id("x"), Close),
                    Row(2,
                        Land, Sp, Vert, Sp, F.Id("v"), Vert, Caret, Grp(D(2)), Eq, F.Id("c"), Sp, Cdot, Sp,
                        Op("Gram"), Open, F.Id("x"), Close, F.Id("c"), Plus, DeltaLower, Caret, Grp(D(2)),
                        Op("det"), Open, Op("Gram"), Open, F.Id("x"), Close, Close),
                    Row(2,
                        Land, Sp, Forall, Open, F.Id("c"), Apos, Colon, Op("Fin"), Open, F.Id("m"), Close, Sp,
                        To, Sp, Mathbb, Grp(F.Id("R")), Close, Open, DeltaLower, Apos, Colon, Mathbb,
                        Grp(F.Id("R")), Close, Comma),
                    Row(3,
                        F.Id("v"), Eq, Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open,
                        F.Id("m"), Close), F.Id("c"), Apos, Underscore, Grp(F.Id("i")), F.Id("x"), Underscore,
                        Grp(F.Id("i")), Plus, DeltaLower, Apos, Sp, Cdot, Sp, Op("cross"), Underscore,
                        Grp(F.Id("b")), Open, F.Id("x"), Close, Sp, Rightarrow, Sp, F.Id("c"), Apos, Eq,
                        F.Id("c"), Sp, Land, Sp, DeltaLower, Apos, Eq, DeltaLower)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The "),
                    M(F.Id("m")),
                    Text(" independent vectors and their normal are "),
                    M(F.Id("m"), Plus, D(1)),
                    Text(" independent vectors in a space of dimension "),
                    M(F.Id("m"), Plus, D(1)),
                    Text(", so they form a basis. The normal is orthogonal to the arguments, and this "
                        + "gives the formula for the length. Here "),
                    M(F.Id("c"), Sp, Cdot, Sp, Op("Gram"), Open, F.Id("x"), Close, F.Id("c")),
                    Text(" is the number "),
                    M(
                        Sum, Underscore, Grp(F.Id("i"), Comma, F.Id("j")), F.Id("c"), Underscore,
                        Grp(F.Id("i")), Langle, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Comma, F.Id("x"),
                        Underscore, Grp(F.Id("j")), Rangle, Sp, F.Id("c"), Underscore, Grp(F.Id("j"))),
                    Text(".")),
                Paragraph(
                    Text("A map with values on the unit sphere therefore satisfies one equation, "),
                    M(
                        F.Id("c"), Sp, Cdot, Sp, Op("Gram"), Open, F.Id("x"), Close, F.Id("c"), Plus,
                        DeltaLower, Caret, Grp(D(2)), Op("det"), Open, Op("Gram"), Open, F.Id("x"), Close,
                        Close, Eq, D(1)),
                    Text(". For three unit vectors in four-space the four coefficients are bound by "
                        + "this equation and by nothing else."))),
            Theorem("equivariant-tuples-rotation-equivariant-iff",
                "rotation_equivariant_iff", "Maps that commute with rotations",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("m"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("E"), Colon,
                        Op("Type"), Close, Comma, SemiSpace, OpenBracket, Op("NormedAddCommGroup"), Open,
                        F.Id("E"), Close, CloseBracket, Comma, SemiSpace, OpenBracket, Op("InnerProductSpace"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("b"), Colon, Op("OrthonormalBasis"), Open, Op("Fin"), Open,
                        F.Id("m"), Plus, D(1), Close, Comma, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close,
                        Close, Comma),
                    Row(1,
                        Forall, Open, F.Id("X"), Colon, Op("Set"), Open, Op("Fin"), Open, F.Id("m"), Close, Sp,
                        To, Sp, F.Id("E"), Close, Close, Open, F.Id("G"), Colon, Open, Op("Fin"), Open,
                        F.Id("m"), Close, Sp, To, Sp, F.Id("E"), Close, Sp, To, Sp, F.Id("E"), Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Comma, SemiSpace,
                        Op("LinearIndependent"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("x"), Close, Close,
                        Sp, Rightarrow),
                    Row(1,
                        Open, Open, Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close,
                        Comma, SemiSpace, Op("det"), Open, F.Id("Q"), Close, Eq, D(1), Sp, Rightarrow, Sp,
                        Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Comma, SemiSpace, F.Id("Q"), Sp,
                        Circ, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Sp, Rightarrow, Sp, F.Id("G"), Open,
                        F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq, F.Id("Q"), Open, F.Id("G"), Open,
                        F.Id("x"), Close, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, Exists, Open, F.Id("c"), Colon, Op("Matrix"), Open, Op("Fin"), Open,
                        F.Id("m"), Close, Comma, Op("Fin"), Open, F.Id("m"), Close, Comma, Mathbb,
                        Grp(F.Id("R")), Close, Sp, To, Sp, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp,
                        Mathbb, Grp(F.Id("R")), Close, Open, DeltaLower, Colon, Op("Matrix"), Open, Op("Fin"),
                        Open, F.Id("m"), Close, Comma, Op("Fin"), Open, F.Id("m"), Close, Comma, Mathbb,
                        Grp(F.Id("R")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("R")), Close, Comma),
                    Row(3,
                        Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Comma, SemiSpace, F.Id("G"), Open,
                        F.Id("x"), Close, Eq, Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open,
                        F.Id("m"), Close), F.Id("c"), Underscore, Grp(F.Id("i")), Open, Op("Gram"), Open,
                        F.Id("x"), Close, Close, F.Id("x"), Underscore, Grp(F.Id("i")), Plus, DeltaLower, Open,
                        Op("Gram"), Open, F.Id("x"), Close, Close, Sp, Cdot, Sp, Op("cross"), Underscore,
                        Grp(F.Id("b")), Open, F.Id("x"), Close, Close)),
                AssessedProvenance.FromLiterature(Scalars),
                Paragraph(
                    Text("The set "),
                    M(F.Id("X")),
                    Text(" contains the tuples on which the map is considered. It can be the set of all "
                        + "independent tuples, or the set of all independent tuples of unit vectors, or "
                        + "any part of them, for example the tuples in an open set. The equation is "
                        + "asked for only when both "),
                    M(F.Id("x")),
                    Text(" and "),
                    M(F.Id("Q"), Sp, Circ, Sp, F.Id("x")),
                    Text(" are in "),
                    M(F.Id("X")),
                    Text(". If "),
                    M(F.Id("X")),
                    Text(" is stable under rotations, this says that "),
                    M(F.Id("G")),
                    Text(" commutes with all rotations. The map "),
                    M(F.Id("G")),
                    Text(" is arbitrary outside "),
                    M(F.Id("X")),
                    Text(", and no continuity is assumed.")),
                Paragraph(
                    Text("Two independent tuples with the same Gram matrix differ by an isometry. In "
                        + "dimension "),
                    M(F.Id("m"), Plus, D(1)),
                    Text(" this isometry can be chosen to be a rotation, since a reflection in the "
                        + "hyperplane spanned by the arguments does not move them. So a map that "
                        + "commutes with rotations is determined on all tuples of "),
                    M(F.Id("X")),
                    Text(" with a given Gram matrix by one value, and its coefficients are the same for "
                        + "all of them. Conversely, every choice of the functions "),
                    M(F.Id("c")),
                    Text(" and "),
                    M(DeltaLower),
                    Text(" gives a map that commutes with rotations.")),
                Paragraph(
                    Text("For maps defined on all tuples this is a known consequence of the invariant "
                        + "theory of the orthogonal group."))),
            Theorem("equivariant-tuples-isometry-equivariant-tfae",
                "isometry_equivariant_tfae", "A mirror sees one coefficient",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("m"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("E"), Colon,
                        Op("Type"), Close, Comma, SemiSpace, OpenBracket, Op("NormedAddCommGroup"), Open,
                        F.Id("E"), Close, CloseBracket, Comma, SemiSpace, OpenBracket, Op("InnerProductSpace"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("b"), Colon, Op("OrthonormalBasis"), Open, Op("Fin"), Open,
                        F.Id("m"), Plus, D(1), Close, Comma, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"), Close,
                        Close, Open, F.Id("x"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, F.Id("E"),
                        Close, Comma),
                    Row(1,
                        Op("LinearIndependent"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("x"), Close, Sp,
                        Rightarrow, Sp, Forall, Open, F.Id("G"), Colon, Open, Op("Fin"), Open, F.Id("m"), Close,
                        Sp, To, Sp, F.Id("E"), Close, Sp, To, Sp, F.Id("E"), Close, Comma),
                    Row(1,
                        Open, Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close, Comma,
                        SemiSpace, Op("det"), Open, F.Id("Q"), Close, Eq, D(1), Sp, Rightarrow, Sp, F.Id("G"),
                        Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq, F.Id("Q"), Open, F.Id("G"), Open,
                        F.Id("x"), Close, Close, Close, Sp, Rightarrow),
                    Row(1,
                        Forall, Open, F.Id("c"), Colon, Op("Fin"), Open, F.Id("m"), Close, Sp, To, Sp, Mathbb,
                        Grp(F.Id("R")), Close, Open, DeltaLower, Colon, Mathbb, Grp(F.Id("R")), Close, Comma,
                        SemiSpace, F.Id("G"), Open, F.Id("x"), Close, Eq, Sum, Underscore, Grp(F.Id("i"), Sp,
                        InMacro, Sp, Op("Fin"), Open, F.Id("m"), Close), F.Id("c"), Underscore, Grp(F.Id("i")),
                        F.Id("x"), Underscore, Grp(F.Id("i")), Plus, DeltaLower, Sp, Cdot, Sp, Op("cross"),
                        Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Sp, Rightarrow),
                    Row(1,
                        Open, Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close, Comma,
                        SemiSpace, F.Id("G"), Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq, F.Id("Q"),
                        Open, Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open, F.Id("m"),
                        Close), F.Id("c"), Underscore, Grp(F.Id("i")), F.Id("x"), Underscore, Grp(F.Id("i")),
                        Plus, Op("det"), Open, F.Id("Q"), Close, DeltaLower, Sp, Cdot, Sp, Op("cross"),
                        Underscore, Grp(F.Id("b")), Open, F.Id("x"), Close, Close, Close),
                    Row(1,
                        Land, Sp, Open, Open, Forall, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close,
                        Close, Comma, SemiSpace, F.Id("G"), Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq,
                        F.Id("Q"), Open, F.Id("G"), Open, F.Id("x"), Close, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, Open, Exists, Open, F.Id("Q"), Colon, Op("O"), Open, F.Id("E"),
                        Close, Close, Comma, SemiSpace, Op("det"), Open, F.Id("Q"), Close, Eq, Minus, D(1), Sp,
                        Land, Sp, F.Id("G"), Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq, F.Id("Q"),
                        Open, F.Id("G"), Open, F.Id("x"), Close, Close, Close),
                    Row(2, Leftrightarrow, Sp, DeltaLower, Eq, D(0)),
                    Row(2,
                        Leftrightarrow, Sp, F.Id("G"), Open, F.Id("x"), Close, Sp, InMacro, Sp, Op("span"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, OpenBrace, F.Id("x"), Underscore, Grp(F.Id("i")),
                        Sp, Mid, Sp, F.Id("i"), Sp, InMacro, Sp, Op("Fin"), Open, F.Id("m"), Close, CloseBrace,
                        Close, Close)),
                AssessedProvenance.FromRepo(Scalars),
                Paragraph(
                    Text("The hypothesis concerns a single tuple "),
                    M(F.Id("x")),
                    Text(" and its images under isometries. The first conclusion compares the value at "
                        + "the image tuple with the image of the value. The coefficients of the "
                        + "arguments are the same. The coefficient of the normal is multiplied by "),
                    M(Op("det"), Open, F.Id("Q"), Close),
                    Text(".")),
                Paragraph(
                    Text("The second conclusion states that four conditions are equivalent. It is "
                        + "enough to test one reflection. If the map commutes with it at "),
                    M(F.Id("x")),
                    Text(", then the coefficient of the normal is zero and the map commutes at "),
                    M(F.Id("x")),
                    Text(" with every isometry. For example, the map "),
                    M(
                        Open, F.Id("x"), Comma, F.Id("y"), Close, Sp, Mapsto, Sp, F.Id("x"), Sp, Times, Sp,
                        F.Id("y")),
                    Text(" in three-space has the coefficients "),
                    M(D(0), Comma, D(0), Comma, D(1)),
                    Text(", and it commutes with no reflection at any independent pair."))),
            Theorem("equivariant-tuples-isometry-equivariant-of-finrank-span",
                "isometry_equivariant_of_finrank_span", "Few arguments see no orientation",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("E"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("NormedAddCommGroup"), Open, F.Id("E"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("InnerProductSpace"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("E"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("I"), Colon, Op("Type"), Close, Open, F.Id("x"), Colon, F.Id("I"),
                        Sp, To, Sp, F.Id("E"), Close, Comma, SemiSpace, Op("dim"), Open, Op("span"), Open,
                        Mathbb, Grp(F.Id("R")), Comma, OpenBrace, F.Id("x"), Underscore, Grp(F.Id("i")), Sp,
                        Mid, Sp, F.Id("i"), Sp, InMacro, Sp, F.Id("I"), CloseBrace, Close, Close, Plus, D(2),
                        Sp, Leq, Sp, Op("dim"), Open, F.Id("E"), Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, F.Id("G"), Colon, Open, F.Id("I"), Sp, To, Sp, F.Id("E"), Close, Sp, To,
                        Sp, F.Id("E"), Close, Comma, SemiSpace, Open, Forall, Open, F.Id("Q"), Colon, Op("O"),
                        Open, F.Id("E"), Close, Close, Comma, SemiSpace, Op("det"), Open, F.Id("Q"), Close, Eq,
                        D(1), Sp, Rightarrow, Sp, F.Id("G"), Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close,
                        Eq, F.Id("Q"), Open, F.Id("G"), Open, F.Id("x"), Close, Close, Close, Sp, Rightarrow),
                    Row(1,
                        F.Id("G"), Open, F.Id("x"), Close, Sp, InMacro, Sp, Op("span"), Open, Mathbb,
                        Grp(F.Id("R")), Comma, OpenBrace, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Mid, Sp,
                        F.Id("i"), Sp, InMacro, Sp, F.Id("I"), CloseBrace, Close, Sp, Land, Sp, Forall, Open,
                        F.Id("Q"), Colon, Op("O"), Open, F.Id("E"), Close, Close, Comma, SemiSpace, F.Id("G"),
                        Open, F.Id("Q"), Sp, Circ, Sp, F.Id("x"), Close, Eq, F.Id("Q"), Open, F.Id("G"), Open,
                        F.Id("x"), Close, Close)),
                AssessedProvenance.FromLiterature(Scalars),
                Paragraph(
                    Text("If the arguments leave at least two dimensions free, then there is no "
                        + "distinguished normal. The reflections in hyperplanes that contain the "
                        + "arguments fix every argument. A product of two of them is a rotation that "
                        + "fixes the arguments, so it fixes "),
                    M(F.Id("G"), Open, F.Id("x"), Close),
                    Text(". Every vector outside the span is moved by at least one of these rotations. "
                        + "The value is therefore in the span, and the map commutes with all isometries "
                        + "at "),
                    M(F.Id("x")),
                    Text(". The dimension is that of a finite-dimensional space. It is counted as zero "
                        + "for a space of infinite dimension, which the hypothesis excludes.")),
                Paragraph(
                    Text("This covers every dependent tuple of "),
                    M(F.Id("m")),
                    Text(" vectors in dimension "),
                    M(F.Id("m"), Plus, D(1)),
                    Text(", and every tuple of fewer than "),
                    M(F.Id("m")),
                    Text(" vectors. So a map that distinguishes a space from its mirror image needs at "
                        + "least as many independent arguments as the dimension minus one. In four-space "
                        + "these are three independent vectors. For maps defined on all tuples the "
                        + "argument is known. Here only the values at one tuple and its images are used."))))));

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
