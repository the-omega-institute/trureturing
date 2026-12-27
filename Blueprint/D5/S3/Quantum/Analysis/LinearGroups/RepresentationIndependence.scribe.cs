using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.LinearGroups;

internal sealed class RepresentationIndependenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.";

    private static readonly LibraryNoteRef Kirillov =
        LibraryNoteRef.Create("D5/L/LieTheory/kirillov2008liegroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Lie algebra of a locally compact group can be computed in any faithful continuous "
            + "representation by invertible elements of a Banach algebra. A continuous homomorphism "
            + "between two such groups induces exactly one homomorphism of these Lie algebras that is "
            + "compatible with the exponentials. In particular two representations of one group give "
            + "isomorphic Lie algebras.",
        H("A homomorphism of groups induces one of the Lie algebras"),
        Blocks(
            Paragraph(
                Text("The rotations of the plane can be written as complex numbers of length one or as "
                    + "real "),
                M(D(2), Sp, Times, Sp, D(2)),
                Text(" matrices. The curves "),
                M(F.Id("t"), Sp, Mapsto, Sp, F.Id("e"), Caret, Grp(F.Id("i"), F.Id("t"))),
                Text(" and "),
                M(F.Id("t"), Sp, Mapsto, Sp, Op("exp"), Open, F.Id("t"), F.Id("J"), Close),
                Text(", where "),
                M(F.Id("J")),
                Text(" is the rotation by a right angle, describe the same motion. The generators "),
                M(F.Id("i")),
                Text(" and "),
                M(F.Id("J")),
                Text(" correspond to each other, although they lie in different algebras. This page "
                    + "shows that such a correspondence always exists and is unique. It also exists for "
                    + "a homomorphism between two different groups.")),
            Paragraph(
                Text("Let "),
                M(F.Id("G")),
                Text(" be a locally compact group and let "),
                M(Rho),
                Text(" be a continuous injective homomorphism from "),
                M(F.Id("G")),
                Text(" into the group "),
                M(F.Id("A"), Caret, Grp(Sp, Times, Sp)),
                Text(" of invertible elements of a real Banach algebra "),
                M(F.Id("A")),
                Text(". An element "),
                M(F.Id("X")),
                Text(" of "),
                M(F.Id("A")),
                Text(" is a generator if the curve "),
                M(F.Id("t"), Sp, Mapsto, Sp, Op("exp"), Open, F.Id("t"), F.Id("X"), Close),
                Text(" comes from a continuous curve in "),
                M(F.Id("G")),
                Text(". The generators form a real Lie algebra "),
                M(Op("Lie"), Open, Rho, Close),
                Text(" with the bracket "),
                M(
                    OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, Eq, F.Id("X"), F.Id("Y"), Minus,
                    F.Id("Y"), F.Id("X")),
                Text(". "),
                Ref("D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra")),
            Theorem("representation-independence-existsunique-generatorsubalgebra-hom",
                "existsUnique_generatorSubalgebra_hom", "Exactly one homomorphism of Lie algebras",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("G"), Comma, F.Id("H"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("TopologicalSpace"), Open, F.Id("G"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("Group"), Open, F.Id("G"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("IsTopologicalGroup"), Open, F.Id("G"), Close, CloseBracket,
                        Comma, SemiSpace, OpenBracket, Op("LocallyCompactSpace"), Open, F.Id("G"), Close,
                        CloseBracket, Comma),
                    Row(1,
                        OpenBracket, Op("TopologicalSpace"), Open, F.Id("H"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("Group"), Open, F.Id("H"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("IsTopologicalGroup"), Open, F.Id("H"), Close, CloseBracket,
                        Comma, SemiSpace, OpenBracket, Op("LocallyCompactSpace"), Open, F.Id("H"), Close,
                        CloseBracket, Comma),
                    Row(0,
                        Forall, Open, F.Id("A"), Comma, F.Id("C"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("NormedRing"), Open, F.Id("A"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("A"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("A"),
                        Close, CloseBracket, Comma),
                    Row(1,
                        OpenBracket, Op("NormedRing"), Open, F.Id("C"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("C"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("C"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, Varphi, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("H"), Close, Close,
                        Comma, SemiSpace, Op("Continuous"), Open, Varphi, Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, Rho, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("A"), Caret, Grp(Sp,
                        Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, Rho, Close, Sp,
                        Rightarrow, Sp, Op("Injective"), Open, Rho, Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, SigmaLower, Colon, Op("Hom"), Open, F.Id("H"), Comma, F.Id("C"), Caret,
                        Grp(Sp, Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, SigmaLower,
                        Close, Sp, Rightarrow, Sp, Op("Injective"), Open, SigmaLower, Close, Sp, Rightarrow),
                    Row(1,
                        Exists, Bang, Open, F.Id("f"), Colon, Op("Hom"), Open, Op("Lie"), Open, Rho, Close,
                        Comma, Op("Lie"), Open, SigmaLower, Close, Close, Close, Comma, SemiSpace, Forall, Open,
                        F.Id("X"), Colon, Op("Lie"), Open, Rho, Close, Close, Open, F.Id("g"), Colon, F.Id("G"),
                        Close, Comma),
                    Row(2,
                        Rho, Open, F.Id("g"), Close, Eq, Op("exp"), Open, F.Id("X"), Close, Sp, Rightarrow, Sp,
                        SigmaLower, Open, Varphi, Open, F.Id("g"), Close, Close, Eq, Op("exp"), Open, F.Id("f"),
                        Open, F.Id("X"), Close, Close)),
                AssessedProvenance.FromRepo(Kirillov),
                Paragraph(
                    Text("Between Lie algebras "),
                    M(Op("Hom")),
                    Text(" means the homomorphisms of real Lie algebras. The condition on "),
                    M(F.Id("f")),
                    Text(" says that "),
                    M(Varphi),
                    Text(" sends the group element with the exponential "),
                    M(Op("exp"), Open, F.Id("X"), Close),
                    Text(" to the one with the exponential "),
                    M(Op("exp"), Open, F.Id("f"), Open, F.Id("X"), Close, Close),
                    Text(". It also holds for "),
                    M(F.Id("t"), F.Id("X")),
                    Text(" with any real number "),
                    M(F.Id("t")),
                    Text(", so "),
                    M(Varphi),
                    Text(" carries the curve of "),
                    M(F.Id("X")),
                    Text(" to the curve of "),
                    M(F.Id("f"), Open, F.Id("X"), Close),
                    Text(". The algebras "),
                    M(F.Id("A")),
                    Text(" and "),
                    M(F.Id("C")),
                    Text(" may have infinite dimension.")),
                Paragraph(
                    Text("For Lie groups this is the classical fact that a homomorphism of groups "
                        + "induces one of the Lie algebras. The statement here assumes only local "
                        + "compactness and allows Banach algebras.")),
                Paragraph(
                    Text("For the proof take a generator "),
                    M(F.Id("X")),
                    Text(" of "),
                    M(Op("Lie"), Open, Rho, Close),
                    Text(" and its curve "),
                    M(GammaLower),
                    Text(" in "),
                    M(F.Id("G")),
                    Text(". The curve "),
                    M(
                        F.Id("t"), Sp, Mapsto, Sp, SigmaLower, Open, Varphi, Open, GammaLower, Open, F.Id("t"),
                        Close, Close, Close),
                    Text(" is continuous and turns sums of times into products. Such a curve in a "
                        + "Banach algebra always has the form "),
                    M(Op("exp"), Open, F.Id("t"), F.Id("Y"), Close),
                    Text(". It is differentiable because an integral of it over a short interval is "
                        + "invertible. This gives "),
                    M(F.Id("f"), Open, F.Id("X"), Close, Eq, F.Id("Y")),
                    Text(".")),
                Paragraph(
                    Text("To see that "),
                    M(F.Id("f")),
                    Text(" respects sums and brackets, consider the representation "),
                    M(
                        F.Id("g"), Sp, Mapsto, Sp, Open, Rho, Open, F.Id("g"), Close, Comma, SigmaLower, Open,
                        Varphi, Open, F.Id("g"), Close, Close, Close),
                    Text(" of "),
                    M(F.Id("G")),
                    Text(" in the product algebra "),
                    M(F.Id("A"), Sp, Times, Sp, F.Id("C")),
                    Text(". Its generators are the pairs "),
                    M(Open, F.Id("X"), Comma, F.Id("f"), Open, F.Id("X"), Close, Close),
                    Text(", and they form a Lie algebra. Both projections are homomorphisms, so "),
                    M(F.Id("f")),
                    Text(" is one as well. Uniqueness holds because "),
                    M(F.Id("Y")),
                    Text(" is the derivative of "),
                    M(Op("exp"), Open, F.Id("t"), F.Id("Y"), Close),
                    Text(" at zero."))),
            Theorem("representation-independence-existsunique-generatorsubalgebra-equiv",
                "existsUnique_generatorSubalgebra_equiv",
                "The Lie algebra does not depend on the representation",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("G"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("TopologicalSpace"), Open, F.Id("G"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("Group"), Open, F.Id("G"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("IsTopologicalGroup"), Open, F.Id("G"), Close, CloseBracket, Comma,
                        SemiSpace, OpenBracket, Op("LocallyCompactSpace"), Open, F.Id("G"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        Forall, Open, F.Id("A"), Comma, F.Id("C"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("NormedRing"), Open, F.Id("A"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("A"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("A"),
                        Close, CloseBracket, Comma),
                    Row(1,
                        OpenBracket, Op("NormedRing"), Open, F.Id("C"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("C"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("C"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, Rho, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("A"), Caret, Grp(Sp,
                        Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, Rho, Close, Sp,
                        Rightarrow, Sp, Op("Injective"), Open, Rho, Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, SigmaLower, Colon, Op("Hom"), Open, F.Id("G"), Comma, F.Id("C"), Caret,
                        Grp(Sp, Times, Sp), Close, Close, Comma, SemiSpace, Op("Continuous"), Open, SigmaLower,
                        Close, Sp, Rightarrow, Sp, Op("Injective"), Open, SigmaLower, Close, Sp, Rightarrow),
                    Row(1,
                        Exists, Bang, Open, F.Id("e"), Colon, Op("Lie"), Open, Rho, Close, Sp, Sim, Sp,
                        Op("Lie"), Open, SigmaLower, Close, Close, Comma, SemiSpace, Forall, Open, F.Id("X"),
                        Colon, Op("Lie"), Open, Rho, Close, Close, Open, F.Id("g"), Colon, F.Id("G"), Close,
                        Comma),
                    Row(2,
                        Rho, Open, F.Id("g"), Close, Eq, Op("exp"), Open, F.Id("X"), Close, Sp, Leftrightarrow,
                        Sp, SigmaLower, Open, F.Id("g"), Close, Eq, Op("exp"), Open, F.Id("e"), Open, F.Id("X"),
                        Close, Close)),
                AssessedProvenance.FromRepo(Kirillov),
                Paragraph(
                    Text("The sign "),
                    M(Sim),
                    Text(" means an isomorphism of real Lie algebras. The condition on "),
                    M(F.Id("e")),
                    Text(" says that "),
                    M(F.Id("X")),
                    Text(" and "),
                    M(F.Id("e"), Open, F.Id("X"), Close),
                    Text(" have the same exponential in "),
                    M(F.Id("G")),
                    Text(". In the example above "),
                    M(F.Id("e")),
                    Text(" sends "),
                    M(F.Id("i")),
                    Text(" to "),
                    M(F.Id("J")),
                    Text(".")),
                Paragraph(
                    Text("This is the preceding theorem for the identity of "),
                    M(F.Id("G")),
                    Text(". It gives homomorphisms in both directions. By uniqueness both composites "
                        + "are the identity, so each is the inverse of the other.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators")),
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
