using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OctantDilationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full octant occupancy after wall-free six-neighbor dilation.",
        H("Universal Coarsening of Octant Dilation"),
        Blocks(
            Paragraph(Text("Each octant is a block of side length w in a cube of side length 2w. "
                + "An initial voxel is lit exactly when its octant belongs to the source set S. "
                + "A step preserves lit voxels and lights their face neighbors inside the cube. "
                + "The block cost is w times the number of axes on which the octant labels differ.")),
            Describe.Lean(DescribeId.Create("octant-dilation-coarsen-reached-iff"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Polycubes/OctantDilation.coarsen_reached_iff"),
                H("Full occupancy has an exact block-distance threshold"),
                StatementSource.FromAuthor(Disp(Occupancy())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A shortest coordinate path stays inside the cube. Hence a voxel "
                    + "is lit after n steps exactly when it is within Manhattan distance n of a seed. "
                    + "In each target block there is one outer corner whose distance to every source "
                    + "block is the block cost. The projection of any other target voxel onto that "
                    + "source block is at most that far away. For n equal to w, full occupancy "
                    + "therefore corresponds to one coarse tick."))), DescribeRole.Theorem))));

    private static Formula Occupancy()
    {
        Formula w = F.Id("w"), n = F.Id("n"), s = F.Id("S"), u = F.Id("u");
        Formula p = F.Id("p"), v = F.Id("v");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula point = new Formula.Power(nat, D(3));
        Formula octant = new Formula.Power(Seq(Mathbb, Grp(F.Id("B"))), D(3));
        Formula allLit = Quantify(Forall, p, point,
            new Formula.Logic(Call("inBlock", w, u, p), FormulaLogicOperator.Implies,
                Call("reached", w, s, n, p)));
        Formula someSource = Quantify(Exists, v, octant,
            new Formula.Logic(Call("S", v), FormulaLogicOperator.And,
                new Formula.Relation(Call("blockCost", w, u, v), FormulaRelationOperator.LessThanOrEqual, n)));
        Formula iff = new Formula.Logic(Group(allLit), FormulaLogicOperator.Iff, Group(someSource));
        return Quantify(Forall, w, nat,
            new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, w),
                FormulaLogicOperator.Implies,
                Quantify(Forall, s, new Formula.TypeArrow(octant, F.Id("Prop")),
                    Quantify(Forall, n, nat, Quantify(Forall, u, octant, iff)))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Group(Formula value) => Seq(Open, value, Close);
    private static Formula Quantify(Formula quantifier, Formula x, Formula type, Formula body) =>
        Seq(quantifier, Sp, Group(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
}
