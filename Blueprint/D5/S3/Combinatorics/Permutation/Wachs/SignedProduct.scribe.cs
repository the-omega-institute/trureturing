using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Wachs;

internal sealed class SignedProductDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/Wachs/SignedProduct.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2024wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Wachs window hull has independent signed block means and cube corners.",
        H("Signed Wachs block coordinates"),
        Blocks(
            Paragraph(Text("Adjacent nonzero integer positions have the same sign. Sign equivariance "
                + "therefore induces a matching of the positive-position path. Its blocks are forced "
                + "by the endpoints. Each block has a value label, a common sign, and an orientation.")),
            Describe.Lean(DescribeId.Create("signed-wachs-generator-image"),
                DeclarationHandle.Create(Root + "image_generators"), H("Exact signed generator image"),
                StatementSource.FromAuthor(Disp(ImageFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("G denotes the signed generators, and T is the linear pair "
                    + "mean and difference map. A is the full signed orbit of the positive "
                    + "block means and C consists of the cube corners. After choosing the mean "
                    + "permutation and signs, the orientation of each block realizes its prescribed "
                    + "difference independently. The integer window entries are signed labels, the means are signed permutations of 3/2, 7/2, and so on, and the difference is the XOR of the common sign and the within-block orientation expressed as plus or minus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-wachs-hull-image"),
                DeclarationHandle.Create(Root + "convexHull_product"), H("Exact signed hull image"),
                StatementSource.FromAuthor(Disp(HullFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Here P is the convex hull of G. The linear equivalence commutes with convex hull. The signed block-mean orbit and the difference cube have independent choices, so their full hull is the Cartesian product."))), DescribeRole.Theorem))));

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
