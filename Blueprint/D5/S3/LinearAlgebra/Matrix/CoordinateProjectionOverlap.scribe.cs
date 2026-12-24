using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class CoordinateProjectionOverlapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The support and rank of two coordinate projectors composed in either order.",
        H("Overlap of Coordinate Projections"),
        Blocks(
            Paragraph(Text("Let the matrix indices form a finite type with decidable equality. "
                + "Over a field K, the projector P with subscript K is diagonal with entry one on the "
                + "indices in S and zero elsewhere. "
                + "The function intersection below returns the indices belonging to both of its arguments.")),
            Theorem("overlap", "Intersecting the retained coordinates", Overlap(),
                "In a diagonal product, each diagonal entry is the product of the two input "
                + "entries. It equals one exactly on the intersection. The rank of a diagonal "
                + "matrix is the number of its nonzero diagonal entries."),
            Paragraph(Text("For the three-axis example, each digit is in {0, 1, 2, 3}. "
                + "The block convention places the low bits of the digits in positions 0–2 "
                + "and the high bits in positions 3–5, with the axes ordered by increasing "
                + "significance in each block. The Morton convention reads the digits directly "
                + "as a base-four number. For either such address map f, U is the image under f "
                + "of the words with all digits in {0, 3}. Put D = P(U) over K and write P(i) for "
                + "the projector over K on the singleton {i}. The dephase map acts on words by zeroing "
                + "the other coordinates.")),
            Theorem("addressedProjection", "Zero composite at 42 and survival on the support",
                Addressed(),
                "Successive remainders and quotients recover the digits of each address. "
                + "The diagonal set therefore keeps its eight elements under either map. "
                + "In the block convention the low and high bits of every retained digit agree, "
                + "so U consists of the multiples of nine from 0 to 63. In the Morton convention "
                + "U = {0, 3, 12, 15, 48, 51, 60, 63} by taking the subset sums of 3, 12 and 48. "
                + "Every Morton address on the diagonal has remainder 0 or 3 modulo four. "
                + "Both supports contain 0 and omit 42. The intersection with a singleton is "
                + "empty if the index is absent and otherwise gives the singleton itself. "
                + "Address injectivity lets us use the diagonal test of dephase after reindexing."))));

    private static DocumentBlock.Describe Theorem(string name, string title, Formula formula, string explanation) =>
        Describe.Lean(DescribeId.Create("coordinate-projection-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Apply(Formula name, params Formula[] args) => new Formula.Apply(name, [..args]);
    private static Formula Call(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula P(Formula set) => Apply(F.Id("P"), set);
    private static Formula Over(Formula field, Formula set) =>
        Apply(Seq(F.Id("P"), Underscore, Grp(field)), set);
    private static Formula Rank(Formula matrix) => Call("rank", matrix);
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula E(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Mem(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula All(Formula binder, Formula body) => Seq(Forall, Sp, binder, Comma, Sp, body);
    private static Formula Group(Formula body) => Seq(Open, body, Close);
    private static Formula Bind(Formula variable, Formula type) => Group(Seq(variable, Sp, Colon, Sp, type));
    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Call(name, type), CloseBracket);
    private static Formula Arrow(Formula a, Formula b) => Seq(a, Sp, To, Sp, b);
    private static Formula And(params Formula[] clauses) => clauses.Aggregate(
        (a, b) => Seq(a, Sp, Land, Sp, b));

    private static Formula Overlap()
    {
        var s = F.Id("S"); var t = F.Id("T");
        var index = Iota; var field = F.Id("K");
        var intersection = Call("intersection", s, t);
        var a = Over(field, s); var b = Over(field, t); var both = Over(field, intersection);
        var ab = Mul(a, b); var ba = Mul(b, a);
        var binders = Seq(Bind(Seq(index, Comma, Sp, field), F.Id("Type")), Sp,
            Instance("Fintype", index), Sp, Instance("DecidableEq", index), Sp, Instance("Field", field));
        return All(binders, All(Bind(Seq(s, Comma, Sp, t), Call("Finset", index)), And(
            E(Rank(a), Card(s)), E(Rank(b), Card(t)),
            E(ab, both), E(ba, both), E(Rank(ab), Card(intersection)))));
    }

    private static Formula Addressed()
    {
        var d = F.Id("D"); var u = F.Id("U"); var i = F.Id("i");
        var f = F.Id("f"); var v = F.Id("v"); var w = F.Id("w");
        var p = P(D(4,2));
        var word = Call("Word", D(4)); var codes = Call("Fin", D(6,4)); var field = F.Id("K");
        var claims = And(E(Rank(d), D(8)), E(Rank(p), D(1)),
            E(Mul(p, d), D(0)), E(Mul(d, p), D(0)), Mem(D(0), u),
            Group(All(Mem(i, u), And(E(Rank(P(i)), D(1)),
                E(Mul(P(i), d), P(i)), E(Mul(d, P(i)), P(i))))),
            Group(All(Bind(v, Arrow(codes, field)), All(Bind(w, word), E(
                Apply(Call("mulVec", d, v), Apply(f, w)),
                Call("dephase", Seq(v, Sp, Circ, Sp, f), w))))));
        var conventions = Group(Seq(E(f, F.Id("blockAddress")), Sp, Lor, Sp, E(f, F.Id("mortonAddress"))));
        return All(Bind(f, Arrow(word, codes)), Seq(conventions, Sp, Longrightarrow, Sp,
            Group(All(Seq(Bind(field, F.Id("Type")), Sp, Instance("Field", field)), claims))));
    }
}
