using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision;

internal sealed class FaceSymmetryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/FaceSymmetry.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coordinate permutations that preserve an iterated edge-sum face are the permutations that fix every "
            + "corner label of its address.",
        H("Coordinate symmetries of edge-sum faces"),
        Blocks(
            Paragraph(Text("The coordinates of an integer lattice are labelled by a finite set, and the "
                    + "standard basis is subdivided repeatedly into central and corner children. A "
                    + "permutation of the labels permutes the faces of this subdivision. The theorem "
                    + "determines which permutations preserve a given face.")),
            Describe.Lean(
                DescribeId.Create("face-symmetry"),
                DeclarationHandle.Create(Module + "face_symmetry"),
                H("The symmetry group of a face"),
                StatementSource.FromAuthor(Disp(SymmetryFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A permutation s of the labels acts on integer vectors by permuting their "
                        + "coordinates, x ↦ x∘s⁻¹, and sends the i-th basis vector to the basis vector with "
                        + "the label s(i). F is the vertex set of the face at the address w. The first "
                        + "statement determines the permutations that map F onto itself: they are the "
                        + "permutations that fix every corner label of the address. If r different corner "
                        + "labels occur in w, there are (n−r)! of them, where n is the number of labels. The "
                        + "order in which the letters occur, their multiplicities and the central letters are "
                        + "irrelevant.")),
                    Paragraph(Text("For a triangle the symmetry group has the order 6 if no corner letter occurs, 2 if "
                        + "exactly one label occurs, and 1 if at least two labels occur.")),
                    Paragraph(Text("A coordinate permutation carries the face at an address to the face at the address "
                        + "with permuted corner letters. This gives one direction. Conversely, let s preserve "
                        + "F. Then s permutes the vertices of the face, say by a permutation r of the labels. "
                        + "Coordinate permutations preserve the standard norm. By the edge law a vertex whose "
                        + "label occurs in the address is the only vertex of the face with its norm, so r "
                        + "fixes the labels that occur in the address. By the first direction, r and s have "
                        + "the same effect on every vertex of the face. The vertices of the face determine "
                        + "the root, because the parent of a child can be recovered up to a division by an "
                        + "integer. So r and s have the same effect on the standard basis, and r = s."))),
                DescribeRole.Theorem))));

    private static Formula Permuted(Formula permutation) =>
        Seq(OpenBrace, Seq(X, Sp, Circ, Sp, new Formula.Power(permutation, new Formula.Negate(Num(1)))),
            Colon, Sp, Member(X, Set), CloseBrace);

    private static Formula SymmetryFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("Fintype", I)), Instance(Fn("DecidableEq", I)),
            Given("w", Fn("List", Fn("Option", I)))),
        Seq(Let("F", Seq(OpenBrace, Fn("face", Constant("standardRoot"), W, Label), Colon, Sp,
            Label, InMacro, Sp, I, CloseBrace)), Semi),
        Seq(Par(All("s", Fn("Perm", I), Equivalent(Equal(Permuted(S), Set),
            All("k", I, Imp(Member(Fn("some", K), W), Equal(new Formula.Apply(S, [K]), K)))))), Sp, Land),
        Equal(Fn("card", Seq(OpenBrace, S, Colon, Sp, Fn("Perm", I), Mid, Sp,
            Equal(Permuted(S), Set), CloseBrace)),
            Seq(Open, Subtract(Fn("card", I), Fn("card", Letters)), Close, Bang))]);

    private static Formula Letters => Seq(OpenBrace, K, InMacro, Sp, I, Mid, Sp,
        Member(Fn("some", K), W), CloseBrace);
    private static Formula I => F.Id("I");
    private static Formula S => F.Id("s");
    private static Formula X => F.Id("x");
    private static Formula K => F.Id("k");
    private static Formula W => F.Id("w");
    private static Formula Set => F.Id("F");
    private static Formula Label => F.Id("i");

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Type => Seq(Operatorname, Grp(F.Id("Type")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Let(string name, Formula value) =>
        Seq(Operatorname, Grp(F.Id("let")), Sp, F.Id(name), Colon, Eq, Sp, value);

    private static Formula Given(string names, Formula type) =>
        Seq(Forall, Sp, F.Id(names), Colon, Sp, type, Comma, Sp);

    private static Formula Instance(Formula content) => Seq(OpenBracket, content, CloseBracket, Sp);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);

    private static Formula Constant(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Par(Formula content) => Seq(Open, content, Close);
}
