using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Wachs;

internal sealed class OrdinaryProductDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2024wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary Wachs window hull maps to the product of a permutation orbit hull and a cube.",
        H("Ordinary Wachs block coordinates"),
        Blocks(
            Paragraph(Text("The inverse positions of each consecutive value pair form an edge of the "
                + "position path. They partition the path into pairs. The first position forces the "
                + "first pair, and the same argument applies to the remaining path. Thus a window "
                + "is specified by a permutation of the blocks and an orientation of each block.")),
            Describe.Lean(DescribeId.Create("ordinary-wachs-generator-image"),
                DeclarationHandle.Create(Root + "generator_image"), H("Exact generator image"),
                StatementSource.FromAuthor(Disp(ImageFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("G denotes the ordinary generators. T takes the mean and the "
                    + "second entry minus the first entry of each consecutive position pair. "
                    + "A consists of permutations of the increasing block means 3/2, 7/2, and so on, and C consists "
                    + "of all orientation sign vectors. The block permutation and the orientations "
                    + "can be recovered from every point of the stated product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-wachs-hull-image"),
                DeclarationHandle.Create(Root + "polytope_image"), H("Exact hull image"),
                StatementSource.FromAuthor(Disp(HullFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Here P is the convex hull of G. The affine equivalence commutes with convex hull, and the convex hull of the Cartesian product of A and C is the product of their convex hulls."))), DescribeRole.Theorem))));

    private static Formula ImageFormula()
    {
        var m = F.Id("m");
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("m"),
            Seq(Mathbb, Grp(F.Id("N"))),
            Equal(Call("image", Call("T", m), Call("G", m)), Seq(Call("A", m), Times, Sp, Call("C", m))));
    }

    private static Formula HullFormula()
    {
        var m = F.Id("m");
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("m"),
            Seq(Mathbb, Grp(F.Id("N"))),
            Equal(Call("image", Call("T", m), Call("P", m)),
                Seq(Call("conv", Call("A", m)), Times, Sp, Call("conv", Call("C", m)))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
