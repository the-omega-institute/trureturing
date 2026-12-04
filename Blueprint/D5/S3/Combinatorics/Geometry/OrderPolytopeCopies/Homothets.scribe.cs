using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class HomothetsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");
    private static readonly LibraryNoteRef BinaryPatterns =
        LibraryNoteRef.Create("D5/L/Combinatorics/codex2026first");
    private static readonly LibraryNoteRef PosetPolytopes =
        LibraryNoteRef.Create("D5/L/Convexity/stanley1986posetpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive scaled translates of triangle-product vertices.",
        H("Positive scaled translates of triangle-product vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("mem-copy"),
                DeclarationHandle.Create(Module + ".mem_copy"),
                H("Membership in a copy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A point belongs to the copy exactly when it is the image of one of the three-by-three-by-three chain vertex indices under the translation and positive scaling."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-inter-copy-le-one"),
                DeclarationHandle.Create(Module + ".card_inter_copy_le_one"),
                H("Intersections at unequal scales"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BinaryPatterns),
                Blocks(Paragraph(Text("Two copies with different positive scales share at most one point. For two distinct shared points, the absolute difference in any coordinate in which they differ equals the scale of each copy, since every template coordinate is binary. This is the unequal-scale argument in the companion note for coordinate-cube vertex patterns."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("copy-injective"),
                DeclarationHandle.Create(Module + ".copy_injective"),
                H("Parameter pairs identify distinct geometric copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coordinatewise minimum of each copy is the translation. A common copy determines the scale because copies at unequal scales meet in at most one point, and each copy has 27 points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("point-unithomothet"),
                DeclarationHandle.Create(Module + ".point_unitHomothet"),
                H("Unit scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At scale one the image of a point is its translate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chainvertex-spec"),
                DeclarationHandle.Create(Module + ".chainVertex_spec"),
                H("Vertices of the two-element chain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(PosetPolytopes),
                Blocks(Paragraph(Text("The vertices of the chain triangle are precisely the binary pairs whose first coordinate is at most its second coordinate. These pairs are the characteristic functions of filters of a two-element chain, as in Stanley’s Corollary 1.3."))),
                DescribeRole.Theorem))));
}
