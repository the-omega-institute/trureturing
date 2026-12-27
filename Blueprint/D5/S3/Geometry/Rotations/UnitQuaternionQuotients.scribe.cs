using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class UnitQuaternionQuotientsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/UnitQuaternionQuotients.";

    private static readonly LibraryNoteRef Kirillov =
        LibraryNoteRef.Create("D5/L/LieTheory/kirillov2008liegroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every rotation of three-space comes from exactly two unit quaternions, which differ by "
            + "their sign. The unit quaternions modulo sign are therefore the rotation group, also as a "
            + "topological space, and the unit quaternions have no other quotients by a group of signs.",
        H("The rotation group as a quotient of the unit quaternions"),
        Blocks(
            Paragraph(
                Text("A quaternion "),
                M(
                    F.Id("w"), Eq, F.Id("a"), Plus, F.Id("b"), F.Id("i"), Plus, F.Id("c"), F.Id("j"), Plus,
                    F.Id("d"), F.Id("k")),
                Text(" has a real part "),
                M(F.Id("a")),
                Text(" and an imaginary part "),
                M(
                    Op("Im"), Open, F.Id("w"), Close, Eq, Open, F.Id("b"), Comma, F.Id("c"), Comma, F.Id("d"),
                    Close),
                Text(", which is a vector of three-space. The quaternions of length one form a group "),
                M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                Text(", the unit sphere of four-space. For "),
                M(F.Id("p")),
                Text(" in this group the map "),
                M(F.Id("w"), Sp, Mapsto, Sp, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p"))),
                Text(" fixes the real part and turns the imaginary part. In this way unit quaternions "
                    + "describe rotations. The quaternions "),
                M(F.Id("p")),
                Text(" and "),
                M(Minus, F.Id("p")),
                Text(" describe the same rotation.")),
            Paragraph(
                Text("The group "),
                M(
                    Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Slash, OpenBrace, D(1), Comma, Minus, D(1),
                    CloseBrace),
                Text(" consists of the classes "),
                M(
                    OpenBracket, F.Id("p"), CloseBracket, Eq, OpenBrace, F.Id("p"), Comma, Minus, F.Id("p"),
                    CloseBrace),
                Text(". On it there is the function "),
                M(
                    Kappa, Open, OpenBracket, F.Id("p"), CloseBracket, Comma, OpenBracket, F.Id("q"),
                    CloseBracket, Close, Eq, Langle, Sp, F.Id("p"), Comma, F.Id("q"), Rangle, Caret, Grp(D(2))),
                Text(", which does not depend on the choice of the signs. "),
                Ref("D5/S3/Quantum/AURICOmega/ProjectiveQuaternionModel.projectiveModel"),
                Text(" The sign "),
                M(Sim),
                Text(" below stands for an isomorphism of groups that is also a homeomorphism.")),
            Theorem("unit-quaternion-quotients-exists-rotation-equiv",
                "exists_rotation_equiv", "Unit quaternions modulo sign are the rotation group",
                Rows(
                    Row(0,
                        Exists, Open, F.Id("e"), Colon, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Slash,
                        OpenBrace, D(1), Comma, Minus, D(1), CloseBrace, Sp, Sim, Sp, Op("SO"), Open, D(3),
                        Close, Close, Comma),
                    Row(1,
                        Open, Forall, Open, F.Id("p"), Colon, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Close,
                        Open, F.Id("w"), Colon, Mathbb, Grp(F.Id("H")), Close, Comma, SemiSpace, F.Id("e"),
                        Open, OpenBracket, F.Id("p"), CloseBracket, Close, Sp, Cdot, Sp, Op("Im"), Open,
                        F.Id("w"), Close, Eq, Op("Im"), Open, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p")),
                        Close, Close),
                    Row(1,
                        Land, Sp, Forall, Open, F.Id("x"), Comma, F.Id("y"), Colon, Mathbb, Grp(F.Id("S")),
                        Caret, Grp(D(3)), Slash, OpenBrace, D(1), Comma, Minus, D(1), CloseBrace, Close, Comma,
                        SemiSpace, Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, Frac, Grp(D(1), Plus,
                        Op("tr"), Open, F.Id("e"), Open, F.Id("x"), Close, F.Id("e"), Open, F.Id("y"), Close,
                        Caret, Grp(Minus, D(1)), Close), Grp(D(4)))),
                AssessedProvenance.FromLiterature(Kirillov),
                Paragraph(
                    Text("The group "),
                    M(Op("SO"), Open, D(3), Close),
                    Text(" consists of the real "),
                    M(D(3), Sp, Times, Sp, D(3)),
                    Text(" matrices "),
                    M(F.Id("R")),
                    Text(" with "),
                    M(F.Id("R"), Caret, Grp(F.Id("T")), F.Id("R"), Eq, D(1)),
                    Text(" and determinant one. The first clause determines the isomorphism "),
                    M(F.Id("e")),
                    Text(". The rotation "),
                    M(F.Id("e"), Open, OpenBracket, F.Id("p"), CloseBracket, Close),
                    Text(" is the one given by "),
                    M(F.Id("w"), Sp, Mapsto, Sp, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p"))),
                    Text(".")),
                Paragraph(
                    Text("Every rotation by an angle "),
                    M(Theta),
                    Text(" about an axis "),
                    M(F.Id("v")),
                    Text(" of length one comes from the quaternion with real part "),
                    M(Op("cos"), Open, Theta, Slash, D(2), Close),
                    Text(" and imaginary part "),
                    M(Sin, Open, Theta, Slash, D(2), Close, F.Id("v")),
                    Text(". This shows that all rotations are reached. A quaternion that gives the "
                        + "identity commutes with "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(F.Id("k")),
                    Text(", so it is real and equals "),
                    M(D(1)),
                    Text(" or "),
                    M(Minus, D(1)),
                    Text(". The map is a homeomorphism because the unit sphere is compact.")),
                Paragraph(
                    Text("The second clause expresses the function "),
                    M(Kappa),
                    Text(" by the angle between two rotations. The trace of a rotation by "),
                    M(Theta),
                    Text(" is "),
                    M(D(1), Plus, D(2), Op("cos"), Open, Theta, Close),
                    Text(", and "),
                    M(
                        Open, D(1), Plus, D(1), Plus, D(2), Op("cos"), Open, Theta, Close, Close, Slash, D(4),
                        Eq, Op("cos"), Open, Theta, Slash, D(2), Close, Caret, Grp(D(2))),
                    Text(". So "),
                    M(Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close),
                    Text(" is one for equal rotations and zero when the two rotations differ by a half "
                        + "turn."))),
            Theorem("unit-quaternion-quotients-equiv-of-kernel-in-sign",
                "equiv_of_kernel_in_sign", "Quotients by signs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("Group"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("TopologicalSpace"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("Hausdorff"), Open, F.Id("K"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("F"), Colon, Op("Hom"), Open, Mathbb, Grp(F.Id("S")), Caret,
                        Grp(D(3)), Comma, F.Id("K"), Close, Close, Comma, SemiSpace, Op("Continuous"), Open,
                        F.Id("F"), Close, Sp, Rightarrow, Sp, Op("Surjective"), Open, F.Id("F"), Close, Sp,
                        Rightarrow),
                    Row(0,
                        Open, Forall, Open, F.Id("p"), Colon, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Close,
                        Comma, SemiSpace, F.Id("F"), Open, F.Id("p"), Close, Eq, D(1), Sp, Rightarrow, Sp,
                        F.Id("p"), Eq, D(1), Sp, Lor, Sp, F.Id("p"), Eq, Minus, D(1), Close, Sp, Rightarrow),
                    Row(1,
                        Open, Exists, Open, F.Id("e"), Colon, F.Id("K"), Sp, Sim, Sp, Mathbb, Grp(F.Id("S")),
                        Caret, Grp(D(3)), Close, Comma, SemiSpace, Forall, Open, F.Id("p"), Colon, Mathbb,
                        Grp(F.Id("S")), Caret, Grp(D(3)), Close, Comma, SemiSpace, F.Id("e"), Open, F.Id("F"),
                        Open, F.Id("p"), Close, Close, Eq, F.Id("p"), Close),
                    Row(1,
                        Lor, Sp, Exists, Open, F.Id("e"), Colon, F.Id("K"), Sp, Sim, Sp, Op("SO"), Open, D(3),
                        Close, Close, Comma, SemiSpace, Forall, Open, F.Id("p"), Colon, Mathbb, Grp(F.Id("S")),
                        Caret, Grp(D(3)), Close, Open, F.Id("w"), Colon, Mathbb, Grp(F.Id("H")), Close, Comma,
                        SemiSpace, F.Id("e"), Open, F.Id("F"), Open, F.Id("p"), Close, Close, Sp, Cdot, Sp,
                        Op("Im"), Open, F.Id("w"), Close, Eq, Op("Im"), Open, F.Id("p"), F.Id("w"), Overline,
                        Grp(F.Id("p")), Close)),
                AssessedProvenance.FromRepo(Kirillov),
                Paragraph(
                    Text("Here "),
                    M(Op("Hom"), Open, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Comma, F.Id("K"), Close),
                    Text(" is the set of group homomorphisms. The kernel of "),
                    M(F.Id("F")),
                    Text(" is a subgroup of "),
                    M(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace),
                    Text(", so there are two cases. If it is trivial, then "),
                    M(F.Id("F")),
                    Text(" is a continuous bijection from a compact space onto a Hausdorff space and "
                        + "hence a homeomorphism. If it is "),
                    M(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace),
                    Text(", then "),
                    M(F.Id("F")),
                    Text(" gives a homeomorphism from the quotient onto "),
                    M(F.Id("K")),
                    Text(", and the quotient is the rotation group.")),
                Paragraph(
                    Text("The statement also says which isomorphism occurs. In the first case it is the "
                        + "inverse of "),
                    M(F.Id("F")),
                    Text(". In the second case it sends "),
                    M(F.Id("F"), Open, F.Id("p"), Close),
                    Text(" to the rotation "),
                    M(F.Id("w"), Sp, Mapsto, Sp, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p"))),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/AURICOmega/ProjectiveQuaternionModel")),
        ]));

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
