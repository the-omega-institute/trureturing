using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ChairTile64StepDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A masked word update agrees with the scalar neighborhood update on a four-by-four-by-four tile.",
        H("Six-Neighbor Readout of a Tile Word"),
        Blocks(Describe.Lean(DescribeId.Create("chair-tile-64-read-step"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Polycubes/ChairTile64Step.read_step"),
            H("Every output bit agrees with the scalar voxel update"),
            StatementSource.FromAuthor(Disp(ReadStep())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The words w and f mark wall sites and lit sites, respectively. "
                + "The index i is zero-based with the x coordinate varying fastest, then y, then z. "
                + "The word update joins the unchanged field with its six masked shifts and clears "
                + "the wall bits. The scalar rule reads the same site and the face neighbors "
                + "inside the tile, then clears the destination if it is a wall. "
                + "Reading through each shift changes the source index by one, four, or sixteen. "
                + "The five masks and the zero fill of the unsigned right shift give exactly "
                + "the coordinate conditions for the six incoming neighbors."))), DescribeRole.Theorem))));

    private static Formula ReadStep()
    {
        Formula w = F.Id("w"), f = F.Id("f"), i = F.Id("i");
        Formula width = Seq(D(6), D(4));
        Formula word = Call("BitVec", width);
        Formula lhs = Call("getLsbD", Call("step", w, f), i);
        Formula rhs = Call("voxelStep", w, f, i);
        return All(w, word, All(f, word, All(i, Call("Fin", width),
            new Formula.Relation(lhs, FormulaRelationOperator.Equal, rhs))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Seq(Open, x, Sp, Colon, Sp, type, Close), Comma, Sp, body);
}
