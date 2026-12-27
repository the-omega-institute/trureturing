using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.LinearGroups;

internal sealed class UnitQuaternionCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover.";

    private static readonly LibraryNoteRef Kirillov =
        LibraryNoteRef.Create("D5/L/LieTheory/kirillov2008liegroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let a connected locally compact group have a faithful continuous representation of finite "
            + "dimension, and let its Lie algebra be su(2). Then the group receives a continuous "
            + "homomorphism from the group of unit quaternions that is onto and identifies at most "
            + "opposite quaternions. In particular the group is compact.",
        H("Connected groups with Lie algebra su(2)"),
        Blocks(
            Paragraph(
                Text("The unit quaternions and the rotations of three-space are two different groups. "
                    + "Near the identity they look the same, and their Lie algebra is the space of "
                    + "skew-Hermitian "),
                M(D(2), Sp, Times, Sp, D(2)),
                Text(" matrices of trace zero, written "),
                M(Op("su"), Open, D(2), Close),
                Text(". This page shows that a connected group of matrices with this Lie algebra is "
                    + "covered by the unit quaternions.")),
            Paragraph(
                Text("Let "),
                M(F.Id("G")),
                Text(" be a locally compact group and "),
                M(Rho),
                Text(" a continuous injective homomorphism from "),
                M(F.Id("G")),
                Text(" into the invertible elements "),
                M(F.Id("A"), Caret, Grp(Sp, Times, Sp)),
                Text(" of a finite-dimensional real algebra "),
                M(F.Id("A")),
                Text(", for example into invertible matrices. The Lie algebra "),
                M(Op("Lie"), Open, Rho, Close),
                Text(" consists of all "),
                M(F.Id("X")),
                Text(" in "),
                M(F.Id("A")),
                Text(" for which "),
                M(F.Id("t"), Sp, Mapsto, Sp, Op("exp"), Open, F.Id("t"), F.Id("X"), Close),
                Text(" comes from a continuous curve in "),
                M(F.Id("G")),
                Text(". "),
                Ref("D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra"),
                Text(" The group of unit quaternions is written "),
                M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                Text(".")),
            Theorem("unit-quaternion-cover-exists-cover-of-generatorsubalgebra-su2",
                "exists_cover_of_generatorSubalgebra_su2", "The unit quaternions cover the group",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("G"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("TopologicalSpace"), Open, F.Id("G"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("Group"), Open, F.Id("G"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("IsTopologicalGroup"), Open, F.Id("G"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("LocallyCompactSpace"), Open, F.Id("G"), Close, CloseBracket,
                        Comma, SemiSpace, OpenBracket, Op("PreconnectedSpace"), Open, F.Id("G"), Close,
                        CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("A"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("NormedRing"), Open, F.Id("A"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("A"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("FiniteDimensional"), Open, Mathbb,
                        Grp(F.Id("R")), Comma, F.Id("A"), Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, Rho, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("A"), Caret, Grp(Sp,
                        Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, Rho, Close, Sp,
                        Rightarrow, Sp, Op("Injective"), Open, Rho, Close, Sp, Rightarrow, Sp, Op("Lie"), Open,
                        Rho, Close, Sp, Sim, Sp, Op("su"), Open, D(2), Close, Sp, Rightarrow),
                    Row(1,
                        Exists, Open, F.Id("F"), Colon, Op("Hom"), Open, Mathbb, Grp(F.Id("S")), Caret,
                        Grp(D(3)), Comma, F.Id("G"), Close, Close, Comma, SemiSpace, Op("Continuous"), Open,
                        F.Id("F"), Close, Sp, Land, Sp, Op("Surjective"), Open, F.Id("F"), Close),
                    Row(2,
                        Land, Sp, Open, Forall, Open, F.Id("p"), Colon, Mathbb, Grp(F.Id("S")), Caret,
                        Grp(D(3)), Close, Comma, SemiSpace, F.Id("F"), Open, F.Id("p"), Close, Eq, D(1), Sp,
                        Rightarrow, Sp, F.Id("p"), Eq, D(1), Sp, Lor, Sp, F.Id("p"), Eq, Minus, D(1), Close),
                    Row(2,
                        Land, Sp, Exists, Open, Beta, Colon, Op("Hom"), Open, Mathbb, Grp(F.Id("H")), Comma,
                        F.Id("A"), Close, Close, Comma, SemiSpace, Op("BijOn"), Open, Beta, Comma, OpenBrace,
                        F.Id("w"), Sp, Mid, Sp, Op("Re"), Open, F.Id("w"), Close, Eq, D(0), CloseBrace, Comma,
                        Op("Lie"), Open, Rho, Close, Close),
                    Row(3,
                        Land, Sp, Forall, Open, F.Id("p"), Colon, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)),
                        Close, Open, F.Id("w"), Colon, Mathbb, Grp(F.Id("H")), Close, Comma, SemiSpace, Rho,
                        Open, F.Id("F"), Open, F.Id("p"), Close, Close, Beta, Open, F.Id("w"), Close, Eq, Beta,
                        Open, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p")), Close, Rho, Open, F.Id("F"), Open,
                        F.Id("p"), Close, Close)),
                AssessedProvenance.FromLiterature(Kirillov),
                Paragraph(
                    Text("Here "),
                    M(Op("Hom"), Open, Mathbb, Grp(F.Id("H")), Comma, F.Id("A"), Close),
                    Text(" is the set of real linear maps, and "),
                    M(Op("BijOn")),
                    Text(" says that "),
                    M(Beta),
                    Text(" maps the quaternions without real part bijectively onto "),
                    M(Op("Lie"), Open, Rho, Close),
                    Text(". So the group element "),
                    M(F.Id("F"), Open, F.Id("p"), Close),
                    Text(" acts on the Lie algebra as the rotation "),
                    M(F.Id("w"), Sp, Mapsto, Sp, F.Id("p"), F.Id("w"), Overline, Grp(F.Id("p"))),
                    Text(".")),
                Paragraph(
                    Text("The sign "),
                    M(Sim),
                    Text(" means an isomorphism of real Lie algebras. The algebra "),
                    M(Op("su"), Open, D(2), Close),
                    Text(" is defined in "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/CompactForm"),
                    Text(". For Lie groups the statement is classical. It follows from the fact that "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(" is simply connected. The proof here does not use manifolds or covering "
                        + "spaces. That "),
                    M(F.Id("G")),
                    Text(" is compact is not assumed. It follows, because "),
                    M(F.Id("G")),
                    Text(" is the image of the compact group "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(".")),
                Paragraph(
                    Text("A quaternion "),
                    M(F.Id("v")),
                    Text(" without real part has the exponential "),
                    M(
                        Op("exp"), Open, F.Id("v"), Close, Eq, Op("cos"), Vert, Sp, F.Id("v"), Vert, Plus,
                        Op("sinc"), Vert, Sp, F.Id("v"), Vert, Sp, Cdot, Sp, F.Id("v")),
                    Text(" with "),
                    M(Op("sinc"), Open, F.Id("t"), Close, Eq, Sin, Open, F.Id("t"), Close, Slash, F.Id("t")),
                    Text(", and every unit quaternion has this form. The Lie algebra gives a linear map "),
                    M(Beta),
                    Text(" from these quaternions to "),
                    M(F.Id("A")),
                    Text(" with "),
                    M(
                        Beta, Open, F.Id("v"), F.Id("w"), Minus, F.Id("w"), F.Id("v"), Close, Eq, D(2),
                        OpenBracket, Beta, Open, F.Id("v"), Close, Comma, Beta, Open, F.Id("w"), Close,
                        CloseBracket),
                    Text(". The homomorphism is defined by "),
                    M(
                        F.Id("F"), Open, Op("exp"), Open, F.Id("v"), Close, Close, Eq, Op("exp"), Open, D(2),
                        Beta, Open, F.Id("v"), Close, Close),
                    Text(", read inside "),
                    M(F.Id("G")),
                    Text(".")),
                Paragraph(
                    Text("It has to be shown that this is well defined and multiplicative. Conjugation by "),
                    M(Op("exp"), Open, D(2), Beta, Open, F.Id("v"), Close, Close),
                    Text(" acts on the elements "),
                    M(Beta, Open, F.Id("w"), Close),
                    Text(" in the same way as conjugation by "),
                    M(Op("exp"), Open, F.Id("v"), Close),
                    Text(" acts on "),
                    M(F.Id("w")),
                    Text(". The elements of "),
                    M(F.Id("G")),
                    Text(" that commute with all "),
                    M(Beta, Open, F.Id("w"), Close),
                    Text(" form a discrete subgroup, and a continuous map from a connected space to a "
                        + "discrete space is constant. This is used twice. All "),
                    M(F.Id("v")),
                    Text(" with "),
                    M(Vert, Sp, F.Id("v"), Vert, Eq, Pi),
                    Text(" have the exponential "),
                    M(Minus, D(1)),
                    Text(", and by connectedness of their sphere they give the same element of "),
                    M(F.Id("G")),
                    Text(". So "),
                    M(F.Id("F")),
                    Text(" is well defined. The map "),
                    M(
                        Open, F.Id("p"), Comma, F.Id("q"), Close, Sp, Mapsto, Sp, F.Id("F"), Open, F.Id("p"),
                        Close, F.Id("F"), Open, F.Id("q"), Close, F.Id("F"), Open, F.Id("p"), F.Id("q"), Close,
                        Caret, Grp(Minus, D(1))),
                    Text(" is constant as well, with the value "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("The image of "),
                    M(F.Id("F")),
                    Text(" contains a neighbourhood of the identity by "),
                    Ref("D5/S3/Quantum/Analysis/LinearGroups/ExponentialChart.exists_exp_chart"),
                    Text(", and a connected group is generated by such a neighbourhood. So "),
                    M(F.Id("F")),
                    Text(" is onto. An element of the kernel commutes with all quaternions "),
                    M(F.Id("w")),
                    Text(", which leaves only "),
                    M(D(1)),
                    Text(" and "),
                    M(Minus, D(1)),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Algebra/PlaneClosedLie/CompactForm")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/Analysis/LinearGroups/ExponentialChart")),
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
