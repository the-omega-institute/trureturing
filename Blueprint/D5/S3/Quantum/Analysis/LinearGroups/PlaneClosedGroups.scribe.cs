using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.LinearGroups;

internal sealed class PlaneClosedGroupsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.";

    private static readonly LibraryNoteRef Kirillov =
        LibraryNoteRef.Create("D5/L/LieTheory/kirillov2008liegroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let a connected locally compact group have a faithful continuous representation by "
            + "orthogonal matrices. Every compact connected Lie group is an example. The span of X, Y "
            + "and [X, Y] is a subalgebra of its Lie algebra for all X and Y exactly when the group is "
            + "commutative, or is the group of unit quaternions, or is the group of rotations of "
            + "three-space.",
        H("Connected orthogonal groups with plane-closed Lie algebra"),
        Blocks(
            Paragraph(
                Text("Rotations of three-space can be composed infinitesimally by the cross product. "
                    + "Two axes and their cross product span everything, and nothing new appears after "
                    + "the first bracket. The theorem below says that this property singles out the "
                    + "rotation group and its double cover, the group of unit quaternions, among all "
                    + "noncommutative connected groups of orthogonal matrices.")),
            Paragraph(
                Text("Let "),
                M(F.Id("G")),
                Text(" be a connected locally compact group with a continuous injective homomorphism "
                    + "into the group "),
                M(Op("O"), Open, F.Id("n"), Close),
                Text(" of orthogonal "),
                M(F.Id("n"), Sp, Times, Sp, F.Id("n")),
                Text(" matrices. Every compact connected Lie group has one. The group "),
                M(F.Id("G")),
                Text(" need not be compact and its image need not be closed. For example, the real line "
                    + "maps into "),
                M(Op("O"), Open, D(4), Close),
                Text(" by the rotations with the angles "),
                M(F.Id("t")),
                Text(" and "),
                M(Sqrt, Grp(D(2)), F.Id("t")),
                Text(" in two orthogonal planes. The Lie algebra "),
                M(Op("Lie"), Open, SigmaLower, Close),
                Text(" may be computed in any continuous injective homomorphism "),
                M(SigmaLower),
                Text(" into the invertible elements "),
                M(F.Id("A"), Caret, Grp(Sp, Times, Sp)),
                Text(" of a real Banach algebra "),
                M(F.Id("A")),
                Text(". It consists of all "),
                M(F.Id("X")),
                Text(" in "),
                M(F.Id("A")),
                Text(" for which "),
                M(F.Id("t"), Sp, Mapsto, Sp, Op("exp"), Open, F.Id("t"), F.Id("X"), Close),
                Text(" comes from a continuous curve in "),
                M(F.Id("G")),
                Text(". "),
                Ref("D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra")),
            Theorem("plane-closed-groups-planeclosed-group-tfae",
                "planeClosed_group_tfae", "Commutative, unit quaternions or rotations",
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
                        Forall, Open, F.Id("n"), Colon, Mathbb, Grp(F.Id("N")), Close, Open, Rho, Colon,
                        Op("Hom"), Open, F.Id("G"), Comma, Op("O"), Open, F.Id("n"), Close, Close, Close, Comma,
                        SemiSpace, Op("Continuous"), Open, Rho, Close, Sp, Rightarrow, Sp, Op("Injective"),
                        Open, Rho, Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, F.Id("A"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("NormedRing"), Open, F.Id("A"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("A"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("A"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, SigmaLower, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("A"), Caret,
                        Grp(Sp, Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, SigmaLower,
                        Close, Sp, Rightarrow, Sp, Op("Injective"), Open, SigmaLower, Close, Sp, Rightarrow),
                    Row(1,
                        Open, Op("PlaneClosed"), Open, Mathbb, Grp(F.Id("R")), Comma, Op("Lie"), Open,
                        SigmaLower, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, Open, Forall, Sp, F.Id("X"), Sp, InMacro, Sp, Op("Lie"), Open,
                        SigmaLower, Close, Comma, F.Id("Y"), Sp, InMacro, Sp, Op("Lie"), Open, SigmaLower,
                        Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, Eq,
                        D(0), Close, Sp, Lor, Sp, Op("Lie"), Open, SigmaLower, Close, Sp, Sim, Sp, Op("su"),
                        Open, D(2), Close),
                    Row(2,
                        Leftrightarrow, Sp, Open, Forall, Open, F.Id("a"), Comma, F.Id("b"), Colon, F.Id("G"),
                        Close, Comma, SemiSpace, F.Id("a"), F.Id("b"), Eq, F.Id("b"), F.Id("a"), Close, Sp, Lor,
                        Sp, F.Id("G"), Sp, Sim, Sp, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Sp, Lor, Sp,
                        F.Id("G"), Sp, Sim, Sp, Op("SO"), Open, D(3), Close, Close),
                    Row(1,
                        Land, Sp, Open, Op("Lie"), Open, SigmaLower, Close, Sp, Sim, Sp, Op("su"), Open, D(2),
                        Close, Sp, Leftrightarrow, Sp, F.Id("G"), Sp, Sim, Sp, Mathbb, Grp(F.Id("S")), Caret,
                        Grp(D(3)), Sp, Lor, Sp, F.Id("G"), Sp, Sim, Sp, Op("SO"), Open, D(3), Close, Close)),
                AssessedProvenance.FromRepo(Kirillov),
                Paragraph(
                    Text("Between Lie algebras the sign "),
                    M(Sim),
                    Text(" means an isomorphism of real Lie algebras. Between groups it means an "
                        + "isomorphism that is also a homeomorphism. The property "),
                    M(Op("PlaneClosed")),
                    Text(" says that the span of "),
                    M(F.Id("X")),
                    Text(", "),
                    M(F.Id("Y")),
                    Text(" and "),
                    M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                    Text(" is always a subalgebra. "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed"),
                    Text(" The group of unit quaternions is written "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(". It is isomorphic to the group "),
                    M(Op("SU"), Open, D(2), Close),
                    Text(" of unitary "),
                    M(D(2), Sp, Times, Sp, D(2)),
                    Text(" matrices of determinant one.")),
                Paragraph(
                    Text("The first equivalence is a statement about Lie algebras. In the representation "),
                    M(Rho),
                    Text(" the Lie algebra consists of skew-symmetric matrices, and "),
                    M(
                        Langle, Sp, F.Id("X"), Comma, F.Id("Y"), Rangle, Eq, Op("tr"), Open, F.Id("X"), Caret,
                        Grp(F.Id("T")), F.Id("Y"), Close),
                    Text(" is an invariant inner product. So "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/CompactForm.planeClosed_iff_of_posDef"),
                    Text(" applies. By "),
                    Ref("D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_equiv"),
                    Text(" the result does not depend on the representation.")),
                Paragraph(
                    Text("For the second equivalence, an abelian Lie algebra makes a neighbourhood of "
                        + "the identity commutative, and this neighbourhood generates the connected "
                        + "group. If the Lie algebra is "),
                    M(Op("su"), Open, D(2), Close),
                    Text(", then the group is the image of "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(" under a homomorphism with kernel in "),
                    M(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace),
                    Text(". "),
                    Ref("D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover.exists_cover_of_generatorSubalgebra_su2"),
                    Text(" Such an image is "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(" or "),
                    M(Op("SO"), Open, D(3), Close),
                    Text(". "),
                    Ref("D5/S3/Geometry/Rotations/UnitQuaternionQuotients.equiv_of_kernel_in_sign")),
                Paragraph(
                    Text("The three possibilities for "),
                    M(F.Id("G")),
                    Text(" exclude each other. The groups "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(" and "),
                    M(Op("SO"), Open, D(3), Close),
                    Text(" are not commutative. They are not isomorphic, because the only elements of "),
                    M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                    Text(" with square one are "),
                    M(D(1)),
                    Text(" and "),
                    M(Minus, D(1)),
                    Text(", while "),
                    M(Op("SO"), Open, D(3), Close),
                    Text(" contains a half turn about every axis.")),
                Paragraph(
                    Text("The orthogonal representation is needed. The group of real "),
                    M(D(2), Sp, Times, Sp, D(2)),
                    Text(" matrices of determinant one is connected and locally compact and has the "
                        + "plane-closed Lie algebra "),
                    M(Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close),
                    Text(", but no continuous injective homomorphism into a group "),
                    M(Op("O"), Open, F.Id("n"), Close),
                    Text(". Connectedness is needed as well: "),
                    M(Op("O"), Open, D(2), Close),
                    Text(" is not commutative, although its Lie algebra has dimension one. The group "
                        + "need not be compact; an example is the real line.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Algebra/PlaneClosedLie/Classification")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Algebra/PlaneClosedLie/CompactForm")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Geometry/Rotations/UnitQuaternionQuotients")),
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
